/*
 * MD5 puro en JavaScript — sin librerías criptográficas.
 *
 * Implementación didáctica y correcta del RFC 1321.
 * - Trabaja con bytes (Uint8Array), no con cadenas.
 * - Soporta actualización por trozos (streaming) sin cargar todo en memoria.
 * - La longitud se codifica en 64 bits little-endian sin usar BigInt.
 *
 * Advertencia: MD5 está roto para fines de seguridad. Sirve para aprender,
 * para checksums accidentales o para interoperar con sistemas heredados.
 */
(function (global) {
  "use strict";

  /* Desplazamientos por ronda: 7,12,17,22 / 5,9,14,20 / 4,11,16,23 / 6,10,15,21 */
  const S = [
    7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22,
    5, 9, 14, 20, 5, 9, 14, 20, 5, 9, 14, 20, 5, 9, 14, 20,
    4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23,
    6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21,
  ];

  /* T[i] = floor(2^32 * |sin(i + 1)|), i = 0..63 */
  const K = new Uint32Array([
    0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee,
    0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501,
    0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be,
    0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821,
    0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa,
    0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8,
    0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed,
    0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a,
    0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c,
    0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70,
    0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x04881d05,
    0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665,
    0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039,
    0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
    0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1,
    0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391,
  ]);

  class MD5 {
    constructor() {
      /* Estado: A, B, C, D como enteros de 32 bits. */
      this.state = new Int32Array([
        0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476,
      ]);
      this.buffer = new Uint8Array(64); // resto no procesado
      this.bufferLength = 0;
      this.totalBytes = 0;
      this._words = new Int32Array(16); // reutilizado en cada bloque
      this.finished = false;
      this.result = null;
    }

    /**
     * Añade datos al hash. Acepta Uint8Array, ArrayBuffer o arrays de bytes.
     * @param {Uint8Array|ArrayBuffer|number[]} data
     * @returns {MD5}
     */
    update(data) {
      if (this.finished) {
        throw new Error("MD5: no se puede actualizar un hash ya finalizado");
      }

      if (typeof data === "string") {
        throw new TypeError(
          "MD5.update espera bytes (Uint8Array); usa md5Text() para cadenas"
        );
      }

      let bytes;
      if (data instanceof Uint8Array) bytes = data;
      else if (data instanceof ArrayBuffer) bytes = new Uint8Array(data);
      else bytes = new Uint8Array(data);

      this.totalBytes += bytes.length;

      let pos = 0;

      /* Completar el bloque que quedó pendiente. */
      if (this.bufferLength > 0) {
        const take = Math.min(64 - this.bufferLength, bytes.length);
        this.buffer.set(bytes.subarray(0, take), this.bufferLength);
        this.bufferLength += take;
        pos = take;

        if (this.bufferLength < 64) return this; // aún no hay bloque completo

        this._compress(this.buffer, 0);
        this.bufferLength = 0;
      }

      /* Procesar bloques completos directamente desde la entrada. */
      while (pos + 64 <= bytes.length) {
        this._compress(bytes, pos);
        pos += 64;
      }

      /* Guardar el resto para la próxima llamada. */
      if (pos < bytes.length) {
        this.buffer.set(bytes.subarray(pos), 0);
        this.bufferLength = bytes.length - pos;
      }

      return this;
    }

    /**
     * Finaliza el hash y devuelve los 16 bytes del resumen.
     * @returns {Uint8Array}
     */
    digest() {
      if (this.finished) return this.result.slice();

      const lo = ((this.totalBytes % 0x20000000) * 8) >>> 0;
      const hi = Math.floor(this.totalBytes / 0x20000000) >>> 0;

      const padLength =
        this.bufferLength < 56 ? 56 - this.bufferLength : 120 - this.bufferLength;

      const tail = new Uint8Array(padLength + 8);
      tail[0] = 0x80; // un bit 1 seguido de ceros

      /* Longitud original en bits, 64 bits little-endian. */
      const end = tail.length;
      tail[end - 8] = lo & 0xff;
      tail[end - 7] = (lo >>> 8) & 0xff;
      tail[end - 6] = (lo >>> 16) & 0xff;
      tail[end - 5] = (lo >>> 24) & 0xff;
      tail[end - 4] = hi & 0xff;
      tail[end - 3] = (hi >>> 8) & 0xff;
      tail[end - 2] = (hi >>> 16) & 0xff;
      tail[end - 1] = (hi >>> 24) & 0xff;

      const originalBytes = this.totalBytes;
      this.update(tail);
      this.totalBytes = originalBytes; // el relleno no cuenta como mensaje

      const out = new Uint8Array(16);
      for (let i = 0; i < 4; i++) {
        const w = this.state[i];
        out[i * 4] = w & 0xff;
        out[i * 4 + 1] = (w >>> 8) & 0xff;
        out[i * 4 + 2] = (w >>> 16) & 0xff;
        out[i * 4 + 3] = (w >>> 24) & 0xff;
      }

      this.finished = true;
      this.result = out;
      return out.slice();
    }

    /** Estado final como cuatro palabras hexadecimales (A, B, C, D). */
    stateHex() {
      return Array.from(this.state, (w) =>
        (w >>> 0).toString(16).padStart(8, "0")
      );
    }

    /** Procesa un bloque de 64 bytes en `offset`. */
    _compress(bytes, offset) {
      const m = this._words;
      for (let j = 0; j < 16; j++) {
        const o = offset + j * 4;
        m[j] =
          bytes[o] |
          (bytes[o + 1] << 8) |
          (bytes[o + 2] << 16) |
          (bytes[o + 3] << 24);
      }

      let a = this.state[0];
      let b = this.state[1];
      let c = this.state[2];
      let d = this.state[3];

      for (let i = 0; i < 64; i++) {
        let f;
        let g;

        if (i < 16) {
          f = (b & c) | (~b & d);
          g = i;
        } else if (i < 32) {
          f = (d & b) | (~d & c);
          g = (5 * i + 1) & 15;
        } else if (i < 48) {
          f = b ^ c ^ d;
          g = (3 * i + 5) & 15;
        } else {
          f = c ^ (b | ~d);
          g = (7 * i) & 15;
        }

        f = (f + a + K[i] + m[g]) | 0;
        a = d;
        d = c;
        c = b;
        b = (b + ((f << S[i]) | (f >>> (32 - S[i])))) | 0;
      }

      this.state[0] = (this.state[0] + a) | 0;
      this.state[1] = (this.state[1] + b) | 0;
      this.state[2] = (this.state[2] + c) | 0;
      this.state[3] = (this.state[3] + d) | 0;
    }
  }

  /* ---------------------------------------------------------------- */
  /* Utilidades                                                        */
  /* ---------------------------------------------------------------- */

  /** Bytes -> cadena hexadecimal minúscula. */
  function toHex(bytes) {
    let out = "";
    for (let i = 0; i < bytes.length; i++) {
      out += bytes[i].toString(16).padStart(2, "0");
    }
    return out;
  }

  /** Hash de bytes; devuelve Uint8Array de 16 bytes. */
  function md5Bytes(data) {
    const h = new MD5();
    h.update(data);
    return h.digest();
  }

  /** Hash de bytes; devuelve 32 caracteres hexadecimales. */
  function md5Hex(data) {
    return toHex(md5Bytes(data));
  }

  /** Hash de una cadena, codificada en UTF-8. */
  function md5Text(text) {
    return md5Hex(new TextEncoder().encode(String(text)));
  }

  /** Vectores de prueba clásicos. */
  const VECTORS = [
    { label: '"" (vacío)', text: "", expected: "d41d8cd98f00b204e9800998ecf8427e" },
    { label: '"a"', text: "a", expected: "0cc175b9c0f1b6a831c399e269772661" },
    { label: '"abc"', text: "abc", expected: "900150983cd24fb0d6963f7d28e17f72" },
    { label: '"message digest"', text: "message digest", expected: "f96b697d7cb7938d525a2f31aaf161d0" },
    { label: '"abcdefghijklmnopqrstuvwxyz"', text: "abcdefghijklmnopqrstuvwxyz", expected: "c3fcd3d76192e4007dfb496cca67e13b" },
    { label: '"ABC…xyz0…9"', text: "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789", expected: "d174ab98d277d9f5a5611c2c9f419d9f" },
    { label: '"1234567890" × 8', text: "12345678901234567890123456789012345678901234567890123456789012345678901234567890", expected: "57edf4a22be3c955ac49da2e2107b67a" },
    { label: '"The quick brown fox…"', text: "The quick brown fox jumps over the lazy dog", expected: "9e107d9d372bb6826bd81d3542a419d6" },
    { label: '"ñandú" (UTF-8)', text: "ñandú", expected: "97e5094e8302a2129151f075165779e2" },
    { label: '"🔒" (UTF-8)', text: "🔒", expected: "c510248f7a3c852bda5d6468e47fa48e" },
  ];

  /**
   * Autocomprobación contra vectores conocidos, bytes binarios y streaming.
   * @returns {{total:number, passed:number, ms:number, failures:Array}}
   */
  function selfTest() {
    const t0 = (typeof performance !== "undefined" ? performance.now() : Date.now());
    const failures = [];
    let total = 0;

    const check = (label, actual, expected) => {
      total++;
      if (actual !== expected) failures.push({ label, expected, actual });
    };

    for (const v of VECTORS) {
      check(v.label, md5Text(v.text), v.expected);
    }

    /* Bytes 0x00..0xff */
    const binary = new Uint8Array(256);
    for (let i = 0; i < 256; i++) binary[i] = i;
    check("bytes 0x00–0xff", md5Hex(binary), "e2c865db4162bed963bfaa9ef6ac18f0");

    /* Streaming en trozos de 7 bytes (cruza límites de bloque). */
    const fox = new TextEncoder().encode(
      "The quick brown fox jumps over the lazy dog"
    );
    const stream = new MD5();
    for (let i = 0; i < fox.length; i += 7) {
      stream.update(fox.subarray(i, i + 7));
    }
    check(
      "streaming en trozos de 7",
      toHex(stream.digest()),
      "9e107d9d372bb6826bd81d3542a419d6"
    );

    /* Actualizaciones en límites exactos de 64 bytes. */
    const ones = new Uint8Array(1000).fill(0x61);
    const pieces = new MD5();
    pieces.update(ones.subarray(0, 1));
    pieces.update(ones.subarray(1, 64));
    pieces.update(ones.subarray(64, 65));
    pieces.update(ones.subarray(65));
    check(
      "streaming 1 + 63 + 1 + 935",
      toHex(pieces.digest()),
      md5Hex(ones)
    );

    /* Un millón de 'a' en trozos de 1000 bytes. */
    const million = new MD5();
    const kilo = new Uint8Array(1000).fill(0x61);
    for (let i = 0; i < 1000; i++) million.update(kilo);
    check(
      "1 000 000 × 'a'",
      toHex(million.digest()),
      "7707d6ae4e027c70eea2a935c2296f21"
    );

    const t1 = (typeof performance !== "undefined" ? performance.now() : Date.now());
    return {
      total,
      passed: total - failures.length,
      ms: t1 - t0,
      failures,
    };
  }

  const api = { MD5, md5Bytes, md5Hex, md5Text, toHex, selfTest, VECTORS };

  /* Exportación para navegador y Node. */
  if (typeof module !== "undefined" && module.exports) {
    module.exports = api;
  }
  global.MD5Lib = api;
})(typeof globalThis !== "undefined" ? globalThis : this);
