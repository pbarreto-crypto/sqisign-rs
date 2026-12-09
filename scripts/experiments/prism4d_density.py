import gmpy2, random, math, sys
random.seed(20261208)
def run(e, n):
    h = e//2 - 1            # a1, a2 < 2^h, so a1^2 + a2^2 < 2^(e-1) and q has exactly e bits
    hits = 0; g1 = 0
    for _ in range(n):
        a1 = random.getrandbits(h) | 1
        a2 = random.getrandbits(h) & ~1
        if a2 == 0: continue
        q = (1 << e) - a1*a1 - a2*a2
        if gmpy2.is_prime(q, 30):
            hits += 1
            if gmpy2.gcd(a1, a2) == 1 and gmpy2.is_prime(a1*a1+a2*a2, 30): g1 += 1
    return hits, g1
for lam, e in ((128,196),(192,260),(256,324)):
    n = 200000
    hits, both = run(e, n)
    print(f"lambda={lam} e={e} digest bits={2*(e//2-2)} q bits={e}: {hits}/{n} prime, "
          f"candidates per hit = {n/hits:.1f} (random odd e-bit: {e*math.log(2)/2:.1f}); "
          f"2^e-q also prime in {both} of the hits")
