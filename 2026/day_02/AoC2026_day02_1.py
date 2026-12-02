"""
Solution to Advent of Code 2026 day 2 part 1

Solved by mapping roygbv to numbers and using direct counting up until the modular values were hit.
More elegant solution would be use have used modular addition with a case to handle being on the same position.
"""
import time
import sys

# tools
# None

def solution(input_file):
	with open(input_file,'r') as file:
		entries = file.read()
	entries = entries.strip()

	# Parsing
	l = {k:v for v,k in enumerate('roygbv')}

	entries = [l[e] for e in entries]
	#print(entries)

	# Solving
	sol = 0
	pos = 0
	for i in entries:
		while True:
			sol += 1
			pos += 1
			pos %= len(l)
			if i == pos:
				break
	return sol


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

