"""
Solution to Advent of Code 2026 day 3 part 2

Solved by running through the array and looking for pairs further down the line, and checking if they have corresponding other corners.
"""
import time
import sys

# tools
# import numpy as np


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
			for jj in range(j+1, nj):
				ii = i + jj-j
				if ii>= ni:
					break
				if entries[i][jj] and entries[ii][j] and entries[ii][jj]:
					sol += 1
	return sol


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

