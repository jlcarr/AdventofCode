"""
Solution to Advent of Code 2026 day 8 part 2

Solved by recursion, finding the relative position of the target index in each block of n repetition then working back to where it came from in the previous n block.
More elegant solution by solving the quadratic equation properly
"""
import time
import sys

# tools
import math


def solution(input_file):
	with open(input_file,'r') as file:
		entries = file.read()
	entries = entries.strip()

	# Parsing
	entries = entries.splitlines()
	entries = [e.split(': ')[-1] for e in entries]
	seed, start, l = entries
	seed, start, l = list(seed), int(start), int(l)
	start += 100000000000000
	#print(seed, start, l )

	# iabs >= len(seed) + n*(n+1)//2
	# 0 >= (1/2)*n**2 + (1/2)*n + len(seed) - iabs
	# -1/2 +- sqrt(1/4 + 2*(iabs - len(seed)))

	# Solving
	def get_char_abs(iabs):
		#print(iabs)
		if iabs < len(seed):
			return seed[iabs]
		#print('\t', len(seed) + n*(n+1)//2)
		n = int(0.5 + math.sqrt(0.25 + 2 * (iabs - len(seed))))

		irel = iabs - (len(seed) + n*(n-1)//2)
		#print('\t', irel, n - 1 - irel)
		irel = n - 1 - irel # reverse
		return get_char_abs(n - 1 + irel)

	return ''.join([get_char_abs(i-1) for i in range(start, start+l)])


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

