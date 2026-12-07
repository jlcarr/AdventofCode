"""
Solution to Advent of Code 2026 day 7 part 2

Solved using numpy to build up the matrix of linear equations from the entries, and then it's linear least squares to solve the improperly constrained set of equations.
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
	entries = [e.split(' ') for e in entries]

	indices = dict()
	for e in entries:
		if 'at' in e:
			if e[0] not in indices:
				indices[e[0]] = len(indices)
		elif 'from' in e:
			if e[0] not in indices:
				indices[e[0]] = len(indices)
			if e[-1] not in indices:
				indices[e[-1]] = len(indices)
		elif 'between' in e:
			if e[0] not in indices:
				indices[e[0]] = len(indices)
			if e[-1] not in indices:
				indices[e[-1]] = len(indices)
			if e[-3] not in indices:
				indices[e[-3]] = len(indices)
	n = len(indices)
	Ax = np.zeros((n,n))
	Bx = np.zeros(n)
	Ay = np.zeros((n,n))
	By = np.zeros(n)

	for i,e in enumerate(entries):
		if 'at' in e:
			pos = tuple(map(int, e[-1].split(',')))
			Ax[i,indices[e[0]]] = 1
			Ay[i,indices[e[0]]] = 1
			Bx[i] = pos[0]
			By[i] = pos[1]
		elif 'from' in e:
			offset = tuple(map(int, e[2].replace('+','').split(',')))
			Ax[i,indices[e[0]]] = 1
			Ay[i,indices[e[0]]] = 1
			Ax[i,indices[e[-1]]] = -1
			Ay[i,indices[e[-1]]] = -1
			Bx[i] = offset[0]
			By[i] = offset[1]
		elif 'between' in e:
			Ax[i,indices[e[0]]] = 2
			Ay[i,indices[e[0]]] = 2
			Ax[i,indices[e[-1]]] = -1
			Ay[i,indices[e[-1]]] = -1
			Ax[i,indices[e[-3]]] = -1
			Ay[i,indices[e[-3]]] = -1
	
	#print(Ax)
	#print(Bx)

	solx = np.linalg.lstsq(Ax, Bx)
	soly = np.linalg.lstsq(Ay, By)
	x = round(solx[0][indices['SHOVEL']])
	y = round(soly[0][indices['SHOVEL']])
	return str(x)+','+str(y)


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

