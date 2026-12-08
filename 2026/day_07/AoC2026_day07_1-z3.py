"""
Solution to Advent of Code 2026 day 7 part 2

Solved using z3 to solve the system of equations, taking into account non-integer solutions
"""
import time
import sys

# tools
import re
import json

import numpy as np
import scipy.ndimage

from collections import Counter, deque
from functools import cache

import z3


def solution(input_file):
	with open(input_file,'r') as file:
		entries = file.read()
	entries = entries.strip()

	# Parsing
	entries = entries.splitlines()
	entries = [e.split(' ') for e in entries]

	solver = z3.Solver()
	vars = dict()

	for e in entries:
		if 'at' in e:
			vx, vy = e[0]+'_x', e[0]+'_y'
			if vx not in vars:
				vars[vx] = z3.Real(vx)
			if vy not in vars:
				vars[vy] = z3.Real(vy)
			pos = tuple(map(int, e[-1].split(',')))
			solver.add(vars[vx] == pos[0])
			solver.add(vars[vy] == pos[1])
		elif 'from' in e:
			vx, vy = e[0]+'_x', e[0]+'_y'
			if vx not in vars:
				vars[vx] = z3.Real(vx)
			if vy not in vars:
				vars[vy] = z3.Real(vy)
			ux, uy = e[-1]+'_x', e[-1]+'_y'
			if ux not in vars:
				vars[ux] = z3.Real(ux)
			if uy not in vars:
				vars[uy] = z3.Real(uy)
			offset = tuple(map(int, e[2].replace('+','').split(',')))
			solver.add(vars[vx] == vars[ux] + offset[0])
			solver.add(vars[vy] == vars[uy] + offset[1])
		elif 'between' in e:
			ax, ay = e[0]+'_x', e[0]+'_y'
			if ax not in vars:
				vars[ax] = z3.Real(ax)
			if ay not in vars:
				vars[ay] = z3.Real(ay)
			vx, vy = e[-3]+'_x', e[-3]+'_y'
			if vx not in vars:
				vars[vx] = z3.Real(vx)
			if vy not in vars:
				vars[vy] = z3.Real(vy)
			ux, uy = e[-1]+'_x', e[-1]+'_y'
			if ux not in vars:
				vars[ux] = z3.Real(ux)
			if uy not in vars:
				vars[uy] = z3.Real(uy)

			solver.add(2 * vars[ax] == vars[ux] + vars[vx])
			solver.add(2 * vars[ay] == vars[uy] + vars[vy])
	#print(solver.assertions())

	if solver.check() == z3.sat:
		model = solver.model()
		return str(model.eval(vars['SHOVEL_x'])) + ',' + str(model.eval(vars['SHOVEL_y']))

	return 


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

