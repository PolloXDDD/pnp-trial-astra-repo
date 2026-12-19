"""Integer bounds for the series occurring in the small-b theorem.
Python 3.8+; no imports outside the standard library.
"""
from math import isqrt


def enclose(N=100000, digits=22):
    scale = 10**digits
    scale3 = scale**3
    sumsq = 0
    prevlow = prevhigh = 0
    lower = upper = 0
    for j in range(1, N + 1):
        sumsq += scale // (j*j)
        # sumsq/scale <= sum_{d<=j} d^(-2) <= (sumsq+j)/scale.
        low = isqrt(isqrt(sumsq * scale3))
        high = isqrt(isqrt((sumsq+j)*scale3)) + 1
        lower += (4 * (low - prevhigh)) // (3*j)
        upper += (4 * (high - prevlow) + 3*j - 1) // (3*j)
        prevlow, prevhigh = low, high
    # By concavity, a_infinity-a_N <= 1/(4N), since S_N >= 1.
    # The series used here is 4/3 sum_j (a_j-a_{j-1})/j.
    upper += (scale + 3*N*(N+1)-1) // (3*N*(N+1))
    return lower,upper,scale


if __name__ == "__main__":
    lo,hi,unit=enclose()
    print(lo, "/ ",unit, "<= coefficient <= ",hi,"/",unit)
    assert lo*10**9>1391767283*unit and hi*10**9<1391767284*unit
    print("Certified: 1.391767283 < coefficient < 1.391767284.")
