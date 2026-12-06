"""
Solution to Advent of Code 2026 day 6 part 2

Given the grid from part one, take all transformations, and compute the offset for 1, and see if it remains valid for 2 and 3.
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


def solution(input_file):
	with open(input_file,'r') as file:
		entries = file.read()
	entries = entries.strip()

	# Parsing
	entries = entries.splitlines()
	entries = [e.split('-') for e in entries]
	entries = [(e[0],e[1].split(',')) for e in entries]
	entries = [(int(e[0]), [int(i) for i in e[1]]) for e in entries]

	G = dict()
	for s,ts in entries:
		if s not in G:
			G[s] = set()
		for t in ts:
			if t not in G:
				G[t] = set()
			G[s].add(t)
			G[t].add(s)
	#print(entries)
	#print(G)
	#print([i for i,c in G.items() if len(c) == 2])

	# Solving

	# get corners
	corners = [i for i,c in G.items() if len(c) == 2]
	corner = corners[0]

	# get top line
	curr = next(iter(G[corner]))
	searched = set([corner, curr])
	grid = [[corner, curr]]
	while len(G[curr]) == 3:
		for v in G[curr]:
			#print(curr, G[curr], v, G[v], (G[v] not in searched and len(G[v]) <= 3))
			if v not in searched and len(G[v]) <= 3:
				searched.add(v)
				grid[0].append(v)
				curr = v
				break
	#print('top row', grid)
	#print(searched)

	# get next lines
	rem = set(G.keys()) - searched
	while rem:
		grid.append([])
		for v in grid[-2]:
			grid[-1].append(next(iter(G[v] & rem)))
			rem.remove(grid[-1][-1])

	test_mappings = {
		1: (11,20),
		2: (10,22),
		3: (12,20)
	}
	test_target = 7
	mappings = {
		1: (47,30),
		2: (29,59),
		3: (56,35)
	}
	target = 2026

	#mappings = test_mappings
	#target = test_target

	rot = lambda g: list(map(list, zip(*reversed(g))))
	vflip = grid[::-1]
	hflip = [r[::-1] for r in grid]
	dflip = [r[::-1] for r in grid[::-1]]

	grids = [
		grid,
		rot(grid),
		rot(rot(grid)),
		rot(rot(rot(grid))),
		vflip,
		rot(vflip),
		rot(rot(vflip)),
		rot(rot(rot(vflip))),
		hflip,
		rot(hflip),
		rot(rot(hflip)),
		rot(rot(rot(hflip))),
		dflip,
		rot(dflip),
		rot(rot(dflip)),
		rot(rot(rot(dflip))),
	]

	for grid in grids:
		#print(np.array(grid))
		indices = {
			v: (i,j)
			for i,row in enumerate(grid)
			for j,v in enumerate(row)
		}
		di = mappings[1][0] - indices[1][0]
		dj = mappings[1][1] - indices[1][1]
		#for v,ij in mappings.items():
		#	print('\t',v, ij, indices[v], (indices[v][0] + di, indices[v][1] + dj))
		if all(
				ij == (indices[v][0] + di, indices[v][1] + dj)
				for v,ij in mappings.items()
			):
			return str(indices[target][0]+di) +','+str(indices[target][1]+dj)
		#print()
	return -1


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

