"""Exact rational checks. No third-party dependencies. Run with Python 3.10+."""
from fractions import Fraction as F
from math import ceil
from itertools import product

count = 0
def check(value):
    global count
    count += 1
    if not value:
        raise AssertionError(count)

def optimal(T, A, C, x, payoff, scale):
    # On each nonconstant piece the only possible maximizers are endpoints
    # and the quadratic vertex. The zero piece loses to the positive optimum.
    check(0 < x <= T and payoff(x) > 0)
    candidates = {F(0), T, A-C, A, A/2, x}
    for z in candidates | {T*i/16 for i in range(17)}:
        if 0 <= z <= T:
            check(payoff(z) == scale*z*max(0,min(C,A-z)))
            check(z == x or payoff(z) < payoff(x))

def clip(w,z):
    return min(w,max(-w,z))

T = F(1)
for n,M,g in product(range(2,10),[F(1,5),F(1),F(4),F(1000)],
                     [F(1,10**7),F(1,5),F(4,5),F(5)]):
    p = F(n-1,n)
    b = M*g/p
    x = min(T,b)
    w = M/(n-1)
    def rev(z):
        return z*(M+(n-1)*clip(w,(x-z)/(n*g)))
    optimal(T,b+x,2*b,x,rev,p/g)
    check(rev(x) == M*x and M*T-rev(x) == M*max(0,T-b))
    rates = [F((i*i+2*i)%11,10) for i in range(n)]
    alloc = [M+sum(clip(w,(j-i)/(n*g)) for j in rates) for i in rates]
    check(min(alloc) >= 0 and sum(alloc) == n*M)
    for G in [M/3,M/2,3*M/4]:
        check((rev(x)<G) == (g<p*G/M**2))
        check(M*min(T,M*(p*G/M**2)/p) == G)
    if b<T:
        check(M*min(T,M*g/F(n,n+1)) < rev(x) and M*b/2 < rev(x))
print('Mobile: N, gamma, rate, revenue, loss (M=T=1)')
for n,g in [(2,F(1,5)),(5,F(1,5)),(10,F(1,5)),(5,F(4,5))]:
    x=min(T,g/F(n-1,n))
    print(n,g,x,x,1-x)
check(1000*min(T,1000*F(1,10**7)/F(4,5)) == F(1,8))

for L,S,T in product([F(4,5),F(1),F(3)], [F(1,100),F(1,5),F(1,2)],
                     [F(1,10),F(1,5),F(1,2),F(3,5),F(1),F(4)]):
    x=min(T,(2*L+S)/3)
    y=min(T,(S+x)/2)
    for l,s,r,t in [(L,S,x,y),(S,L,y,x)]:
        optimal(T,l+t,L+S,r,lambda z:z*(l+min(s,max(-l,t-z))),F(1))
    check((y<x)==(S<T))
    if T >= (2*L+S)/3:
        check(x-2*L/3==S/3 and y*y/S>x*x/L and S+x-y==y)
        check(9*(y*y*L-x*x*S)==L**3-S**3)
    elif T>S:
        check(y*y/S-x*(L+y-x)/L == (x-S)**2/(4*S)+x*(x-S)/(2*L))
check(F(3,5)**2/F(4,5)==F(9,20) and F(2,5)**2/F(1,5)==F(4,5))

def treaty(n,k,g,beta,c):
    h=g/(1-beta*k/n)
    r=min(F(1),max(1-h*c,(1+h)/2))
    q=min(c,max(F(0),(1/h-1)/2))
    return h,r,q,1-(n-k)*q/k,r*(1+q)

for n in range(3,10):
    c=F(1,n-1)
    for k,g in product(range(2,n),[F(1,10),F(1,2),F(7,10),F(1),F(2),1/(1+2*c)]):
        prev=None
        for beta in sorted({F(i,8) for i in range(9)} | {
                z for z in [n*(1-g)/k,n*(1-g)/(k-1)] if 0<=z<=1}):
            h,r,q,I,O=treaty(n,k,g,beta,c)
            j,s,f,J,D=treaty(n,k-1,g,beta,c)
            for H,R,Q,V in [(h,r,q,O),(j,s,f,D)]:
                def pay(z):
                    return z*(1+min(c,(1-z)/H))
                optimal(F(1),H+1,H+H*c,R,pay,1/H)
                check(V==pay(R) and Q==min(c,(1-R)/H))
            check(0<=I<=1 and k*I+(n-k)*(1+q)==n)
            check((r==1)==(beta>=n*(1-g)/k))
            check((D<=I)==(beta>=n*(1-g)/(k-1)))
            if beta:
                check((D<=I)==(k>=max(2,ceil(1+n*(1-g)/beta))))
            else:
                check((D>I)==(g<1))
                for G in [F(1,2),F(9,10),F(99,100)]:
                    check((I>=G)==(k>=max(1,ceil(n*q/(1-G+q)))))
            if prev:
                H,R,Q=prev
                check(h>H and q<=Q)
                if H<1 and (1/H-1)/2<=c:
                    check(r>R and q<Q)
                if (1/h-1)/2>=c:
                    check(r<R and q==Q)
            prev=h,r,q
print('Treaty: beta, h, rate, inflow, member, exit (N=5,k=3,g=7/10,c=1/4)')
for beta in [F(0),F(1,4),F(1,2),F(3,4),F(1)]:
    h,r,q,I,_=treaty(5,3,F(7,10),beta,F(1,4))
    print(beta,h,r,q,I,treaty(5,2,F(7,10),beta,F(1,4))[-1])
check(ceil(5*F(3,14)/(1-F(9,10)+F(3,14)))==4)
for phi,a,B in product([F(i,8) for i in range(9)],[F(1,2),F(1),F(2)],[F(1),F(4)]):
    H=phi*B/(4*a)
    M=(1-phi)*B
    G=F(1,2)
    check((H>=G)==(phi>=4*a*G/B))
    for i in range(21):
        x=F(i,20)
        check(H-phi*B*x*(1-a*x)==phi*B*a*(x-1/(2*a))**2>=0)
    if M and H+M>G:
        p=F(4,5)
        for g in [F(1,100),F(1),p*abs(G-H)/M**2]:
            check((H+M*min(1,M*g/p)<G)==(g<p*(G-H)/M**2))
print('PASS',count,'exact rational checks')
