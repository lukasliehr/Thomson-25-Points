"""Split a stream only between whole trees. C++ checks all splits within each tree."""

from io import BytesIO


def require(test):
    if not test:
        raise ArithmeticError("invalid tree framing")


def parts(data):
    buf = BytesIO(data)
    n = int(buf.readline())

    def sub():
        header = buf.readline().decode().split()
        if header[0] == "L":
            require(len(buf.read(5570 * 4)) == 5570 * 4)
        else:
            require(header[0] == "S")
            sub()
            sub()

    rows = {}
    for _ in range(n):
        pos = buf.tell()
        idx = int(buf.readline())
        require(idx not in rows)
        sub()
        rows[idx] = data[pos : buf.tell()]
    require(len(rows) == n and n > 0 and buf.read() == b"")
    return rows


def split(rows, jobs):
    require(jobs >= 1)
    n = min(jobs, len(rows))
    chunks = [[] for _ in range(n)]
    loads = [0] * n
    for idx in sorted(rows, key=lambda i: -len(rows[i])):
        j = loads.index(min(loads))
        chunks[j].append(idx)
        loads[j] += len(rows[idx])
    for ids in chunks:
        yield set(ids), f"{len(ids)}\n".encode() + b"".join(rows[i] for i in ids)
