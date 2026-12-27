"""Transport of certificate streams beyond the single-file size limit."""
from contextlib import contextmanager
from pathlib import Path
from shutil import copyfileobj
from tempfile import TemporaryFile


@contextmanager
def stream(path):
    p=Path(path)
    parts=sorted(p.parent.glob(p.name+'.[0-9][0-9][0-9]'))
    if not parts:
        with p.open('rb') as f:yield f
        return
    expected=[p.with_name(p.name+f'.{i:03d}') for i in range(len(parts))]
    if parts!=expected or p.exists():
        raise ValueError(f'Missing or ambiguous stream pieces for {p}')
    with TemporaryFile() as out:
        for part in parts:
            with part.open('rb') as f:copyfileobj(f,out,1<<20)
        out.seek(0)
        yield out
