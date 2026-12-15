"""W184 extra checks (referee): mirror conjugacy and the forced-starts mechanism on the depth-42 list."""
import re
# (1) Y = Z + 1 conjugates 8Z' = 9Z + b to the mirror 8Y' = 9Y - (1-b)
for z in range(0,200000):
    for b in (0,1):
        if (9*z+b)%8: continue
        z1=(9*z+b)//8; y=z+1; c=1-b
        assert (9*y-c)%8==0 and (9*y-c)//8==z1+1
print("conjugacy Y=Z+1, bit complement: verified for 0<=Z<200000")
# z=0 with b=0 forever <-> mirror Y=1 with c=1 forever; Collatz state 3Z-7=-7 runs the 3x+1 cycle -7,-10,-5
T=lambda y: (3*y+1)//2 if y%2 else y//2
y=-7; orb=[y]
for _ in range(3): y=T(y); orb.append(y)
print("3x+1 shortcut from -7:",orb,"(the mirror of the 3x-1 cycle 7,10,5)")
# (2) forced starts: every forward state z_j of a listed start that still has >= 42 rounds left and is <= 2^91 is itself listed
X=128*4**42
L=[tuple(map(int,l.split())) for l in open('../out/enum_plus_42.out') if re.fullmatch(r'\d+ \d+',l.strip())]
S={z for z,_ in L}; pairs=0
for z,life in L:
    u=z
    for j in range(1,life-42+1):
        u=(9*u+7)//8
        if u<=X:
            assert u in S; pairs+=1
print("forward states re-found in the depth-42 list:",pairs)
