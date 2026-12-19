from fractions import Fraction as F
c,e=F('.33332'),F('.00001')
assert 3*c+e+F('.00003')<=1
assert 4*c<200000*e and 4*c*F('.585')<1-e
for a,b,g,T in [('.04924','.04809','.44','.93551'),
                ('.049797','.049051','.454','.93436')]:
    theta=1-c*(F(a)+3*F(b))+F(g)*e
    print(float(theta))
    assert theta<F(T)
