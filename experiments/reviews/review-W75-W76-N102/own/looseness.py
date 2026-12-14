import math
M57 = 1757005233341168997617774376331015505287   # W57 M_56 = M_57 (confirmed in review-W54-W58)
M58 = 20693163619743062435978042030089743254919
for n, M, mk in ((57, M57, 381727), (58, M58, 381727)):
    b = (27*M - 56)/16
    print(n, 3*n-5, 'bound=%.4e' % b, 'm_k=%d' % mk, 'log10 ratio=%.2f' % math.log10(b/mk))
x = 2*M57 - 5
print('B-start restart (3x+1)/4 =', (3*x+1)//4, ' (27x+23)/32 =', (27*x+23)//32)
print('381727 + 1 =', 381728, '= 2^5 *', 381728 // 32, '-> first five decisions odd')
