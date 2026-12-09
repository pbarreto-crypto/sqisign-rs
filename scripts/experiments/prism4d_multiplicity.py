# Mean multiplicity of the map (a1, a2) -> q = 2^e - a1^2 - a2^2 on the hash's box:
# mu = 2^n * Pr[two independent digests give the same q], n = 2(e/2 - 2) digest bits,
# over all digests and over the accepted ones (q prime).
import numpy as np, sys, math
def sieve(limit):
    s = np.ones(limit + 1, dtype=bool); s[:2] = False
    for i in range(2, int(limit**0.5) + 1):
        if s[i]: s[i*i::i] = False
    return s
for e in range(16, 34, 2):
    h = e // 2 - 2
    a1 = (2*np.arange(1 << h, dtype=np.int64) + 1)
    a2 = (2*np.arange(1 << h, dtype=np.int64))
    n = (a1[:, None]**2 + a2[None, :]**2).ravel()
    q = (1 << e) - n
    vals, cnt = np.unique(q, return_counts=True)
    cnt = cnt.astype(np.float64)
    mu_all = (cnt**2).sum() / cnt.sum()
    isp = sieve(1 << e)[vals] if e <= 30 else None
    if isp is None:
        # deterministic Miller-Rabin for 64-bit via python ints on the distinct values would be slow; skip primes
        mu_p = float('nan'); maxp = 0; gam = float('nan')
    else:
        cp = cnt[isp]
        mu_p = (cp**2).sum() / cp.sum(); maxp = cp.max(); gam = cp.sum() / cnt.sum()
    print(f"e={e:2d} digest bits={2*h:2d}  mu(all)={mu_all:6.3f}  mu(prime q)={mu_p:6.3f}  max mult={int(cnt.max()):4d} (prime q: {int(maxp)})  density of primes={gam:.4f}", flush=True)
