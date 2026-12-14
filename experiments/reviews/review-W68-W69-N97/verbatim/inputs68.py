from tail56 import minimum,digits

for n in range(24,57):
    u=minimum(n)
    print(n,u,digits(u,n))
# If the minimizer survives, monotonicity makes it the next minimum too.
assert digits(u,57)
print(57,u,digits(u,57))
