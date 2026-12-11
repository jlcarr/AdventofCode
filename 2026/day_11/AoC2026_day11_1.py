"""
Solution to Advent of Code 2026 day 11 part 2

Solved by simply applying the rules one at a time.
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
	entries = [e.split(' ') for e in entries]
	instrs = []
	for e in entries:
		req = tuple()
		if 'if' in e:
			req = (e[-2], int(e[-1]))
		if '+' in e:
			instrs.append(('+', int(e[4])) + req)
		else:
			instrs.append(('-', int(e[2])) + req)
	#print(instrs)

	# Solving
	acc = 2026
	for e in instrs:
		if len(e) > 2:
			if e[-2] == '>' and not (acc > e[-1]):
				continue
			if e[-2] == '<' and not (acc < e[-1]):
				continue
		if e[0] == '+':
			acc += e[1]
		if e[0] == '-':
			acc = e[1] - acc
		
	return acc


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

