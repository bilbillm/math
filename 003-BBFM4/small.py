from math import prod
from itertools import product
# Individual coins are distinguished. Enumerate all masks for small rows.
for n in range(1,8):
    coins=[j for j in range(1,n+1) for _ in range((n//j).bit_length())]
    a=[0]*(sum(coins)+1)
    for sel in product([0,1],repeat=len(coins)):
        a[sum(x*b for x,b in zip(sel,coins))]+=1
    d=len(a)-1
    gaps=[(j,a[j]*a[j]-a[j-1]*a[j+1]) for j in range(1,d)]
    print(n,d,[j for j,x in gaps if x<0],[j for j,x in gaps if x==0])

