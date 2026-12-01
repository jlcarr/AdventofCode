"""
Solution to Advent of Code 2026 day 1 part 1

Solved using Counter and sorted.
More elegant solution using Numpy is possible.
"""
import time
import sys

# tools
from collections import Counter


def solution(input_file):
	with open(input_file,'r') as file:
		entries = file.read()
	entries = entries.strip()

	# Parsing
	entries = entries.splitlines()
	entries = [int(e) for e in entries]
	#print(entries)

	# Solving
	counts = Counter(entries)
	counts = sorted([(v,k) for k,v in counts.items()])
	#print(counts)

	return counts[-1][1] * counts[-2][1] * counts[-3][1]


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

