"""Counterexample search for the harmonic reciprocal remainder.

Python 3.14.8, python-flint 0.9.0 (FLINT 3.6.0), SymPy 1.14.0.
Run: python audit.py. No network or input files. No reliance on Python asserts.
All checks fail closed: even an indeterminate ball comparison is a failure.
"""
import math
import platform
import random
import flint
from flint import arb, ctx, fmpq as Q
import sympy as sp

SEED = 227581
COUNT = 1_000_000
TRIALS = 4096
POWERS = (1, 2, 3, 6, 9, 12, 25, 50, 100, 200, 500, 1000)


def require(ok, info):
    if not ok:
        raise ArithmeticError(info)


def algebra():
    # Independent moment construction. The zeta(2j) evaluation gives the
    # (2j-1)-power Bose integral with the leading factor 2 as |B_2j|/(2j).
    t, x = sp.symbols("t x", positive=True)
    I = sp.Integer
    a, b = sp.Rational(1, 4), sp.Rational(3, 5)
    c = sp.Rational(341, 350)
    bose = [abs(sp.bernoulli(2*j))/(2*j) for j in range(1, 7)]
    fermi = [r*(1-I(2)**(-2*j-1)) for j, r in enumerate(bose)]
    mu = [a**(k+1)/(2*(k+1)) + sum(
        sp.binomial(k,j)*a**(k-j)*fermi[j] for j in range(k+1))
        for k in range(6)]
    require(mu == [sp.Rational(1,6), sp.Rational(1,30),
                   sp.Rational(4,315), sp.Rational(1,105),
                   sp.Rational(16,1155), sp.Rational(1528,45045)], mu)
    print("Stieltjes moments:", mu)
    L = 1/(2*t) - bose[0]/t**2 - 2*sum(
        (-1)**k*r/t**(k+1) for k,r in enumerate(mu[:3]))
    U = L + (bose[1]+2*mu[3])/t**4
    for expr, num in (
        (1-(6*t+b+c/(t+2))*U, 169302*x**2+421622*x+113527),
        ((6*t+b+c/(t-1))*L-1, 57729*x+111266)):
        # Compare primitive numerators after clearing positive denominators.
        p, d = sp.cancel(expr.subs(t, x+2)).as_numer_denom()
        require(sp.expand(p-num)==0, (p, num))
        for w in (p, d):
            require(min(sp.Poly(w, x).all_coeffs()) > 0, w)
    require(L.subs(t, 6)+sp.Rational(1,20) == sp.Rational(2101,27216),
            "first-step lower bound")
    # Independent formal inversion to degree 2 beyond 6t. Does not assume
    # that either L or U is itself the true gap.
    residue = sp.series(1/U-6*t, t, sp.oo, 3).removeO()
    require(sp.cancel(residue-b-c/t+sp.Rational(2789,3500)/t**2)==0, residue)
    print("Cleared numerators and denominators: positive coefficients.")
    print("Formal expansion of 1/U - 6t through t^-2:", residue)
    # Check the four derivatives of the elementary proof, as a separate test.
    p = x/2-x**2/12
    P = x/6-x**2/30+4*x**3/315
    for f, slope in ((p, -x**4/(6*(1+x)**3)),
                     (p+x**4/120, x**6*(x**2+5*x+5)/(30*(1+x)**5))):
        h = f-f.subs(x,x/(1+x))-sp.log(1+x)+x/(1+x)
        require(h.subs(x,0)==0 and sp.cancel(sp.diff(h,x)-slope)==0, f)
    for f, slope in ((P,8*x**8*(9-x**2)/(105*(1-x**2)**4)),
                     (P-x**4/105,-32*x**10*(5-x**2)/(105*(1-x**2)**5))):
        h = (f.subs(x,x**2/(1-x))-f.subs(x,x**2/(1+x))
             -(sp.log(1+x)-sp.log(1-x))/2+x)
        require(h.subs(x,0)==0 and sp.cancel(sp.diff(h,x)-slope)==0, f)
    print("Four zero values and four differentiated residuals: exact.")
    # Extra controls: the original shifts are not optimal, even for t >= 2.
    for expr, num in (
        (1-(6*t+b+c/(t+sp.Rational(7,4)))*U,
         266994*x*x+622534*x+79319),
        ((6*t+b+c/(t-sp.Rational(1,3)))*L-1, 9989*x+11306)):
        p, d = sp.cancel(expr.subs(t,x+2)).as_numer_denom()
        require(sp.expand(p-num)==0, (p,num))
        for w in (p,d):
            require(min(sp.Poly(w,x).all_coeffs()) > 0, w)
    # Sign transfer and continuous monotonicity, checked algebraically.
    a, h = sp.symbols("a h")
    r = 2*t+h-2*a
    G = 1/(1/(2*t+a)-2/(6*t+h))-6*t
    for arg, target in ((t,-4*(3*a-h)**2), (a,(6*t+h)**2),
                        (h,-2*(2*t+a)**2)):
        require(sp.cancel(r**2*sp.diff(G,arg)-target)==0, arg)
    p = 1/(2*t)-1/(12*t**2)
    e = 1/(120*t**4)-1/(252*t**6)
    v = 1/(2*t**2)-1/(6*t**3)+1/(30*t**5)-2*p**2-4*p*e
    poly = 105*x**4+714*x**3+1743*x**2+1704*x+478
    require(sp.cancel((-7560*t**8*v).subs(t,x+2)-poly)==0,"slope")
    print("Tighter shifts, three partial derivatives and slope polynomial: exact.")
    # Three higher-order drops used in the sharp-shift follow-up.
    p6 = x/2-x**2/12+x**4/120-x**6/252
    P5 = P-x**4/105+16*x**5/1155
    Q6 = P5-1528*x**6/45045
    B = p6-p6.subs(x,x/(1+x))-sp.log(1+x)+x/(1+x)
    bp = -x**8*(5*x**4+35*x**3+98*x**2+126*x+63)/(210*(1+x)**7)
    require(B.subs(x,0)==0 and sp.cancel(sp.diff(B,x)-bp)==0, "p6")
    for f, slope in (
        (P5,32*x**12*(191-26*x**2-5*x**4)/(1155*(1-x**2)**6)),
        (Q6,-128*x**14*(3045+266*x**2-255*x**4)/(15015*(1-x**2)**7))):
        h = (f.subs(x,x**2/(1-x))-f.subs(x,x**2/(1+x))
             -(sp.log(1+x)-sp.log(1-x))/2+x)
        require(h.subs(x,0)==0 and sp.cancel(sp.diff(h,x)-slope)==0, f)
    beta = sp.Rational(2789,3410)
    K = sp.Rational(791675,2441901)
    l = (p6-2*P5).subs(x,1/t)
    r = (x/2-x**2/12+x**4/120-2*Q6).subs(x,1/t)
    v = U-2*mu[4]/t**5
    require(sp.cancel(l-v+bose[2]/t**6)==0,"lower from moments")
    require(sp.cancel(r-v-2*mu[5]/t**6)==0,"upper from moments")
    def T(w,y):
        return c*y-(t+w)*(1-(6*t+b)*y)
    for d in (l,r):
        series = sp.series(c*d/(1-(6*t+b)*d)-t,t,sp.oo,2)
        require(sp.cancel(series.removeO()-beta+K/t)==0, series)
    y = t-30
    for expr, num, den in (
        (T(beta-K/(t-4),l),
         586114045*t**3+11986539039*t**2+5800312494*t+542106730,
         22563165240*t**6*(t-4)),
        (-T(beta-K/(t+7),r),
         11952353523*y**3+836778509826*y**2+17710072415508*y+100848323819576,
         97773716040*t**6*(t+7))):
        require(sp.cancel(expr-num/den)==0, expr)
        for w in (num,den):
            require(min(sp.Poly(w.subs(t,x+30),x).all_coeffs()) > 0, w)
    print("Three higher drops, shift expansion and two tail certificates: exact.")


def shift_boxes():
    # Rational recurrence for real digamma at x -> x+4 or integer x -> 5.
    b,c = Q(3,5),Q(341,350)
    def bounds(x,k):
        t=x*(x+1)
        s=(x+k)*(x+k+1)
        require((s-t).denominator == 1, "noninteger shift")
        delta = (2*sum(1/(x+j) for j in range(1,k+1))
                 -sum(1/(t+j) for j in range(1,int(s-t)+1)))
        d=1/(6*s)-1/(60*s**2)-8/(315*s**3)+Q(23,840)/s**4-Q(32,1155)/s**5
        lo,hi=d-1/(252*s**6)+delta,d+Q(3056,45045)/s**6+delta
        require(0 < lo < hi < 1/(6*t+b), ("gap box",x))
        def shift(v):
            return c*v/(1-(6*t+b)*v)-t
        return shift(lo),shift(hi)
    for n,(a,z) in enumerate(((7778,7779),(7870,7880),(7980,7990),
                              (8040,8050),(8050,8090)),1):
        l,u=bounds(Q(n),5-n)
        require(Q(a,10000)<l<u<Q(z,10000),("small shifts",n))
    l,u=bounds(Q(9,8),4)
    require(Q(777659,10**6)<l<u<Q(777660,10**6), "9/8 box")
    print("Exact rational shift boxes: indices 1..5 passed.")
    print("Real counterexample: 0.777659 < A(9/8) < 0.777660 < 0.7778 < A(1).")


def gamma_box():
    # DLMF 5.11.2 and 5.11(ii), psi(64)=H_63-gamma. No floating input.
    # ln(2)=2*atanh(1/3); bound the remaining powers by a geometric tail.
    J, m = 80, 64
    lo = sum(Q(2,(2*j+1)*3**(2*j+1)) for j in range(J))
    hi = lo + Q(9,4*(2*J+1)*3**(2*J+1))
    def B(k):
        return sum(Q.bernoulli(2*j)/(2*j*m**(2*j)) for j in range(1,k+1))
    s, r = sorted([B(12), B(13)])
    q = Q.harmonic(m-1)+Q(1,2*m)
    return q-6*hi+s, q-6*lo+r


def exact_test():
    g, G = gamma_box()
    require(0 < G-g < Q(1,10**38), G-g)
    print("Rational enclosure of gamma, width <", "1e-38")
    prev = prevA = None
    for n in range(1,257):
        t = n*(n+1)
        d = Q.harmonic(t)-2*Q.harmonic(n)
        require(g+d > 0, ("rational sign", n))
        lo = 1/(G+d)-6*t
        hi = 1/(g+d)-6*t
        require(Q(3,5)+Q(341,350*(t+2)) < lo <= hi
                < Q(3,5)+Q(341,350*(t-1)) and hi < 1,
                ("rational endpoints",n))
        require(prev is None or hi < prev, ("rational monotonicity",n))
        a = Q(341,350)/(hi-Q(3,5))-t
        z = Q(341,350)/(lo-Q(3,5))-t
        require(Q(7778,10000)<a<=z<Q(2789,3410), ("rational shifts",n))
        require(prevA is None or prevA<a, ("rational shift increase",n))
        prevA = z
        prev = lo
    print("Exact rational enclosures: n=1..256 passed, 255 F drops and A rises.")


def check(n):
    t = n*(n+1)
    ctx.prec = max(256, 6*t.bit_length()+160)
    # psi(t+1)-2 psi(n+1) is D, not D-gamma or D+gamma.
    D = arb(t+1).digamma()-2*arb(n+1).digamma()
    require(D > 0, ("ball gap", n))
    y = 1/D
    F = y-6*t
    b,c = arb(3)/5,arb(341)/350
    require(b+c/(t+2) < F < b+c/(t-1), ("ball bounds",n,F))
    require(y.floor().unique_fmpz()==6*t, ("ball floor", n))
    A = c/(F-b)-t
    beta, K = arb(2789)/3410, arb(791675)/2441901
    require(arb(7778)/10000 < A < beta, ("ball shift",n,A))
    if n >= 5:
        require(beta-K/(t-4)<A<beta-K/(t+7), ("ball tail",n,A))
    return F,A


def ordered(left,right):
    return left[0] > right[0] and left[1] < right[1]


def search():
    prev = None
    for n in range(1,COUNT+1):
        cur = check(n)
        require(prev is None or ordered(prev,cur), ("dense pair", n))
        prev = cur
        if n in (1,2,3,10,100,5000,10000,COUNT):
            print("n =",n,"F in",cur[0].str(28),"A in",cur[1].str(22))
    print("Dense interval:",COUNT,"positive gaps, bounds and floors;",
          COUNT-1,"F drops and A rises. Last precision:",ctx.prec,"bits.")
    rng = random.Random(SEED)
    for _ in range(TRIALS):
        k = rng.randint(21,256)
        n = 2**(k-1)+rng.getrandbits(k-1)
        require(ordered(check(n),check(n+1)), ("random pair", n))
    print("Random pairs:",TRIALS,"passed. Seed =", SEED)
    for k in POWERS:
        n = 10**k
        left,mid,right = check(n-1),check(n),check(n+1)
        require(ordered(left,mid) and ordered(mid,right), ("power triple",k))
    print("Power-of-ten triples:", len(POWERS), "passed. Last precision:",
          ctx.prec, "bits.")
    n = 10**1000
    t = n*(n+1)
    F,A = check(n)
    print("Scaled error at 10^1000:",((F-arb(3)/5)*t).str(32))
    print("Scaled shift at 10^1000:",((arb(2789)/3410-A)*t).str(32))
    # Outside the theorem. The natural zero-index extension fails the floor.
    ctx.prec = 256
    require((1/arb.const_euler()).floor().unique_fmpz()==1, "zero control")
    print("Outside domain: at zero, floor = 1 and predicted value = 0.")


def roundoff():
    # Deliberately unsafe binary64 arithmetic, NOT the test of the theorem.
    ctx.prec = 256
    g = arb.const_euler()
    for n in (5000,10000,10**7):
        t = n*(n+1)
        Hn, Ht = arb(n+1).digamma()+g, arb(t+1).digamma()+g
        d = (float(g)+float(Ht))-2.0*float(Hn)
        print("Binary64 n =",n,"gap =",d,"floor error =",
              math.floor(1.0/d)-6*t if d else "undefined")


def extension():
    ctx.prec = 256
    def gap(x):
        return (x*(x+1)+1).digamma()-2*(x+1).digamma()
    def stress(x):
        t = x*(x+1)
        d = gap(x)
        F = 1/d-6*t
        # Trigamma is the Hurwitz zeta function with exponent 2.
        g = (2*x+1)*arb(2).zeta(t+1)-2*arb(2).zeta(x+1)
        slope = -g/d**2-6*(2*x+1)
        b,c = arb(3)/5,arb(341)/350
        require(d > 0 and slope < 0 and F < 1 and
                b+c/(t+arb(7)/4) < F < b+c/(t-arb(1)/3), ("real", x))
    for j in range(4097):
        stress(1+arb(j)/1024)
    stress(arb(2).sqrt())
    stress(arb.pi())
    print("Real extension: 4097 grid points, sqrt(2), pi passed.")
    x = arb(9)/8
    t = x*(x+1)
    A = (arb(341)/350)/(1/gap(x)-6*t-arb(3)/5)-t
    require(arb(777659)/10**6<A<arb(777660)/10**6,"9/8 independent")
    print("Direct digamma A(9/8) in",A.str(26))
    for x in [arb(-1)/2, arb(1)/2, arb(3)/2, arb(2).sqrt()]:
        y = 1/gap(x)
        print("No floor extension: x =",x.str(14),"floor =",y.floor().unique_fmpz(),
              "6t =",(6*x*(x+1)).str(16))


if __name__ == "__main__":
    print("Python",platform.python_version(),"python-flint",flint.__version__,
          "FLINT",flint.__FLINT_VERSION__,"SymPy",sp.__version__)
    algebra()
    shift_boxes()
    exact_test()
    search()
    extension()
    roundoff()
    print("Completed without a failed or indeterminate in-domain check.")
