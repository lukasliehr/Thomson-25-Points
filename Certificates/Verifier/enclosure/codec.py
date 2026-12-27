"""Lossless storage for integer matrices on nearby binary leaves."""

import io
import struct
import numpy as np

LENGTH = 13 * 25 * 16 + 25 + 69 * 29
MAGIC = b"N25trees1\n"


def encode(raw):
    stream = io.BytesIO(raw)
    head = []
    arrays = []

    def line():
        text = stream.readline()
        head.append(text)
        return text

    def visit():
        token = line().split()[0]
        if token == b"S":
            visit()
            visit()
        elif token == b"L":
            arrays.append(stream.read(4 * LENGTH))
        else:
            raise ValueError("invalid tree")

    for _ in range(int(line())):
        line()
        visit()
    if stream.read():
        raise ValueError("trailing bytes")
    header = b"".join(head)
    a = np.frombuffer(b"".join(arrays), dtype="<u4").reshape(-1, LENGTH)
    diff = a.copy()
    diff[1:] = a[1:] - a[:-1]
    zig = (diff << 1) ^ (np.uint32(0) - (diff >> 31))
    planes = zig.astype("<u4").view(np.uint8).reshape(-1, 4).T
    return MAGIC + struct.pack("<Q", len(header)) + header + planes.tobytes()


def decode(raw):
    if not raw.startswith(MAGIC):
        return raw
    (n,) = struct.unpack_from("<Q", raw, len(MAGIC))
    start = len(MAGIC) + 8
    lines = raw[start : start + n].splitlines(keepends=True)
    data = np.frombuffer(raw[start + n :], dtype=np.uint8).reshape(4, -1)
    z = np.ascontiguousarray(data.T).view("<u4").reshape(-1, LENGTH)
    diff = (z >> 1) ^ (np.uint32(0) - (z & 1))
    arr = np.cumsum(diff, axis=0, dtype=np.uint32).astype("<u4")
    result = bytearray()
    p = 0
    for header in lines:
        result.extend(header)
        if header.startswith(b"L "):
            result.extend(arr[p].tobytes())
            p += 1
    if p != len(arr):
        raise ValueError("wrong number of leaves")
    return bytes(result)
