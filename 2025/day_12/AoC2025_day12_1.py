"""
Solution to Advent of Code 2025 day 12 part 1

Solved using backtracking. The problem in general is a giant SAT problem, however it is a trick problem: every problem either trivially unsolvable (the number of spaces needed to be occupied by the presents surpasses the available floor space) or is quickly solved by backtracking.
"""
import time
import sys

# tools
import re
import json

import numpy as np
import scipy.ndimage

from collections import Counter, deque
from functools import cache

import z3

def solution(input_file):
	with open(input_file,'r') as file:
		entries = file.read()
	entries = entries.strip()

	# Parsing
	entries = entries.split('\n\n')

	presents = entries[:-1]
	presents = [p.splitlines() for p in presents]
	presents = {int(p[0][:-1]): list(map(list,p[1:])) for p in presents}
	presents = {k: (np.array(v) == '#').astype(int) for k,v in presents.items()}

	regions = entries[-1].splitlines()
	regions = [r.split(': ') for r in regions]
	floors = [tuple(map(int,f.split('x'))) for f,r in regions]
	reqs = [list(map(int,r.split(' '))) for f,r in regions]

	#print(presents)
	#print(floors)
	#print(reqs)

	# Solving
	transformed_presents = dict()
	for k,v in presents.items():
		transformed = [v]
		for vv in [v[:,::-1], v[::-1,:], np.rot90(v, k=1), np.rot90(v, k=2), np.rot90(v, k=3)]: # 2 flips, 
			if not any(np.allclose(vv, vvv) for vvv in transformed):
				transformed.append(vv)
		transformed_presents[k] = transformed
	#print(transformed_presents[0])
	#print([len(v) for v in transformed_presents.values()])

	sol = 0
	for iprob, (f,r) in enumerate(zip(floors,reqs)):
		tot = sum(int(presents[i].sum())*c for i,c in enumerate(r))
		#print(iprob, tot, len(floor))
		if tot > f[0]*f[1]:
			continue

		floor = tuple(set([(x,y) for x in range(f[0]) for y in range(f[1])]))

		req = []
		for i,c in enumerate(r):
			req += [i] * c
		#print(req)

		@cache
		def rec(floor, ireq):
			#print(ireq, len(req), len(floor))
			floor = set(floor)
			#if ireq > len(req):
			#	for i in range(f[0]):
			#		print(''.join('.' if (i,j) in floor else '#' for j in range(f[1])))
			if ireq == 0:
				return True
			r = req[ireq]
			for fp in transformed_presents[r]:
				for x,y in sorted(list(floor)):
					rm = set([(x+xx,y+yy) for xx in range(3) for yy in range(3) if fp[yy,xx]])
					if rm <= floor: # is a subset
						floor -= rm
						if rec(tuple(sorted(floor)), ireq-1):
							return True
						floor |= rm
			# fail
			return False
		
		sol += rec(floor, len(req)-1)
		#sol += 1
		
	return sol


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

