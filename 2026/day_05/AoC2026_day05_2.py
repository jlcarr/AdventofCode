"""
Solution to Advent of Code 2026 day 5 part 2

Solved similar to part 1, but no longer capping depth, and discarding instructions that go over value limit.
"""
import time
import sys

# tools
import re


def solution(input_file):
	with open(input_file,'r') as file:
		entries = file.read()
	entries = entries.strip()

	# Parsing
	#entries = re.findall(r'\[(.+)\]', entries)
	entries = entries[1:-1].split('] [')
	#print(entries)
	instrs = []
	for e in entries:
		if e.startswith('*'):
			instrs.append(('*', int(e[1])))
		elif e.startswith('/'):
			instrs.append(('/', int(e[1])))
		elif '->' in e:
			instrs.append(('>', e[0], e[-1]))
		elif e == 'oct':
			instrs.append(('oct',))
		elif e == 'bksp':
			instrs.append(('bksp',))
		else:
			instrs.append(('', int(e[0])))
	#print(instrs)

	# Solving
	sol = set([0])
	q = set([0])
	while q:
		v = q.pop()
		for e in instrs:
			vtemp = 0
			if e[0] == '*':
				vtemp = v * e[1]
			elif e[0] == '/':
				vtemp = v // e[1]
			elif e[0] == '>':
				vtemp = int(str(v).replace(e[1], e[2]))
			elif e[0] == 'oct':
				vtemp = int(oct(v)[2:])
			elif e[0] == 'bksp':
				vtemp = v // 10
			else:
				vtemp = v * 10 + e[1]

			if vtemp >= 10**4 or vtemp in sol:
				continue
			sol.add(vtemp)
			q.add(vtemp)
	return sum(sol)


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

