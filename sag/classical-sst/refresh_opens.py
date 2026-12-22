# refresh_opens.py LOG [prefix=file ...] [old=new ...]
# Keep passing entries; regenerate failing ones from LOG (seg --opened);
# drop entries naming no declaration; add the unlisted declarations whose
# names start with a given prefix to the given file.
import re, sys, glob
log = sys.argv[1]
adds = [a.split('=') for a in sys.argv[2:] if '=' in a and a.split('=')[1].endswith('.opens')]
renames = [a.split('=') for a in sys.argv[2:] if '=' in a and not a.split('=')[1].endswith('.opens')]
order, decl = [], {}
for l in open(log):
    m = re.match(r'  Theory\.(\S+) \(.*?opened \d+:(.*)$', l)
    if m:
        order.append(m.group(1))
        decl[m.group(1)] = [re.sub(r'\*\d+$', '', x) for x in m.group(2).split()]
def short(full):
    p = full.split('.')
    return '.'.join(p[-2:]) if len(p) > 1 else full
def matches(n, full):
    f = full[len('Theory.'):] if full.startswith('Theory.') else full
    return f == n or f.endswith('.' + n)
listed = set()
files = {}
for fn in sorted(glob.glob('*.opens')):
    out = []
    for line in open(fn):
        if ':' not in line or line.startswith('--'):
            out.append(line.rstrip('\n')); continue
        n, rest = line.split(':', 1)
        for a, b in renames:
            if n.startswith(a): n = b + n[len(a):]
        key = n
        if n not in decl:
            cands = [d for d in decl if d.endswith('.' + n)]
            if len(cands) == 1: key = cands[0]
            else:
                print('drop', fn, n); continue
        listed.add(key)
        ds = rest.split(); act = decl[key]
        ok = all(any(matches(d, x) for d in ds) for x in act) and all(any(matches(d, x) for x in act) for d in ds)
        if not ok:
            ds = []
            for x in act:
                s = short(x)
                if s not in ds: ds.append(s)
            print('regen', fn, n, len(ds))
        out.append(n + ':' + ''.join(' ' + d for d in ds))
    files[fn] = out
for pre, fn in adds:
    out = files[fn]
    for i, n in enumerate(order):
        if n.startswith(pre) and n not in listed and 'open#' not in n:
            ds = []
            for x in decl[n]:
                s = short(x)
                if s not in ds: ds.append(s)
            # after the previous declaration listed in this file
            pos = len(out)
            for j in range(i - 1, -1, -1):
                k = next((t for t, l in enumerate(out) if l.split(':')[0] == order[j]), None)
                if k is not None: pos = k + 1; break
            out.insert(pos, n + ':' + ''.join(' ' + d for d in ds))
            listed.add(n); print('add', fn, n)
for fn, out in files.items():
    open(fn, 'w').write('\n'.join(out) + '\n')
