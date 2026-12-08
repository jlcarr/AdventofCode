"""
Solution to Advent of Code 2026 day 8 part 2

Solved by constructing the string as described, using dynamic lists to avoid reallocation for concatenation.
"""
import time
import sys

# tools


def solution(input_file):
	with open(input_file,'r') as file:
		entries = file.read()
	entries = entries.strip()

	# Parsing
	entries = entries.splitlines()
	entries = [e.split(': ')[-1] for e in entries]
	seed, start, l = entries
	seed, start, l = list(seed), int(start), int(l)
	#print(seed, start, l )

	# Solving
	n = 1
	while len(seed) < start + l:
		seed += seed[n-1:2*n-1][::-1]
		n += 1
		#print(n-1, ''.join(seed))
	return ''.join(seed[start-1:start-1+l])


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

