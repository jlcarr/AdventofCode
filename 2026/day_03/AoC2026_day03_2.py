"""
Solution to Advent of Code 2026 day 3 part 2

Solve similarly to part one, but looking for all other first quadrant vectors or pairs, then rotating going through the points to check for squares.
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
	entries = [[c == '#' for c in e] for e in entries]
	#entries = np.array(entries, dtype=int)
	#print(entries)

	# Solving
	ni, nj = len(entries), len(entries[0])
	sol = 0
	for i in range(ni):
		for j in range(nj):
			if not entries[i][j]:
				continue
			for ii in range(i, ni):
				for jj in range(j+1, nj):
					di, dj = ii-i, jj-j
					#print(i,j, di,dj)
					itemp, jtemp = i+di, j+dj
					valid = True
					for k in range(3):
						#print(itemp, jtemp)
						valid = valid and (0 <= itemp < ni) and (0 <= jtemp < nj) and entries[itemp][jtemp]
						if not valid:
							break
						di, dj = -dj, di # rot
						itemp, jtemp = itemp+di, jtemp+dj

					if valid:
						sol += 1
					#print()
	return sol


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

