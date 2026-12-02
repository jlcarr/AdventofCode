"""
Solution to Advent of Code 2026 day 2 part 2

Solved by counting the colors and greedily using them, counting back from the best, with modular arithmetic to track position.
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
	l = {k:v for v,k in enumerate('roygbv')}
	il = list('roygbv')

	entries = [l[e] for e in entries]
	counts = Counter(entries)
	tot = len(entries)
	#print(counts)

	# Solving
	pos = 0
	while tot > 0:
		for v in range(len(l)):
			k = (pos - v) % len(l)
			if counts[k] > 0:
				#print(pos, len(l) - v, k, il[pos%len(l)], il[k%len(l)], counts)
				counts[k] -= 1
				tot -= 1
				pos += len(l) - v
				break
	return pos


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

