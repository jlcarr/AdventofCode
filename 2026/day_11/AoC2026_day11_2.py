"""
Solution to Advent of Code 2026 day 11 part 2

Solved by going through the instructions in inverse order, and noticing there are 2 possibilities on conditionals (they were applied or not) leading to a branch in prior values, which can be filtered to valid or not by the conditional. The number is larger, but we can group into a set of ranges, sorting and merging them after each step. Applying the conditional logic to the ranges may split them.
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

	acc2s = [(2026,2026)]
	for i,e in enumerate(instrs[::-1]):
		n = sum(accu+1-accl for accl,accu in acc2s)
		r = (acc2s[-1][-1]+1-acc2s[0][0])
		#print(i,len(instrs), len(acc2s), n,r,n/r, (acc2s[0][0], acc2s[-1][-1]))
		acc1s = []
		for (acc2l, acc2u) in acc2s:
			acc1l,acc1u = acc2l,acc2u
			if e[0] == '+':
				acc1l,acc1u = acc2l-e[1],acc2u-e[1]
			if e[0] == '-':
				acc1l,acc1u = tuple(sorted([e[1]-acc2l,e[1]-acc2u]))
			if len(e) == 2:
				acc1s.append((acc1l,acc1u))
			if len(e) > 2:
				if e[-2] == '>':
					if acc1l > e[-1]:
						acc1s.append((acc1l,acc1u))
					elif acc1u > e[-1]:
						acc1s.append((e[-1]+1,acc1u))
					if acc2u <= e[-1]:
						acc1s.append((acc2l,acc2u))
					elif acc2l <= e[-1]:
						acc1s.append((acc2l,e[-1]))
				if e[-2] == '<':
					if acc1u < e[-1]:
						acc1s.append((acc1l,acc1u))
					elif acc1l < e[-1]:
						acc1s.append((acc1l,e[-1]-1))
					if acc2l >= e[-1]:
						acc1s.append((acc2l,acc2u))
					elif acc2u >= e[-1]:
						acc1s.append((e[-1],acc2u))
		acc2s = []
		for accl,accu in sorted(acc1s):
			if not acc2s:
				acc2s.append((accl,accu))
				continue
			if acc2s[-1][-1]+1 >= accl:
				acc2s[-1] = (acc2s[-1][0],accu)
			else:
				acc2s.append((accl,accu))

	#print(acc2s)
	return sum(accu+1-accl for accl,accu in acc2s)


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

