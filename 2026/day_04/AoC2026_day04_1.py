"""
Solution to Advent of Code 2026 day 4 part 1

Solved by for each entry running over candidate lengths up to the length of the target string and for each position checking the character would be unique or '?'.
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


def solution(input_file):
	with open(input_file,'r') as file:
		entries = file.read()
	entries = entries.strip()

	# Parsing
	entries = entries.splitlines()
	entries = [list(e) for e in entries]
	#print(entries)

	# Solving
	sol = 0
	for e in entries:
		#print(e)
		l = len(e)
		for d in range(1, l+1):
				n = l // d + bool(l % d)
				#print(d, n)
				valid = True
				for i in range(d):
					cs = set(e[ic*d + i] for ic in range(n) if ic*d + i < l)
					#print(i, cs, len(cs) > 2 or (len(cs) == 2 and '?' not in cs))
					if len(cs) > 2 or (len(cs) == 2 and '?' not in cs):
						valid = False
						break
				#print(valid)
				#print()
				if valid:
					sol += d
					break
	return sol


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

