"""
Solution to Advent of Code 2026 day 6 part 2

Solved by getting the corners by only having 2 edges, take one as a start and get a starting edge by traversing non-4-edge neighbors, then that immediately allows us to build up the grid row by row.
"""
import time
import sys

# tools
import numpy as np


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
	#print(grid)	
	#print(len(grid), len(grid[0]))
		
	return grid[len(grid)//2][len(grid[0])//2]


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

