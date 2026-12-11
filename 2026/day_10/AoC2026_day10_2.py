"""
Solution to Advent of Code 2026 day 10 part 2

Solved by keep state as tuples of all robot positions, and using A* with max robot distance to the goal, distance precomputed as a distance field from running BFS from the targets.
"""
import time
import sys

# tools
from collections import deque
import heapq


def solution(input_file):
	with open(input_file,'r') as file:
		entries = file.read()
	entries = entries.strip()

	# Parsing
	entries = [[list(row) for row in e.splitlines()] for e in entries.split('\n\n')]

	#print('\n'+ '\n\n'.join('\n'.join(''.join(row) for row in e) for e in entries) +'\n')

	# Solving
	def state(e, t):
		return tuple(sorted([
			(i,j)
			for i,row in enumerate(e)
			for j,c in enumerate(row)
			if c == t
		], key=lambda x:x[-1]))

	def h(state, target):
		#return 0
		return max(
			abs(si-it) + abs(sj-jt) 
			for (si,sj),(it,jt) in zip(state,target)
		)
		return sum(
			min(
				abs(si-it) + abs(sj-jt) 
				for it,jt in target
			)
			for si,sj in state
		)

	def search(e):
		curr = state(e, '@')
		costs = {curr:0}
		target = state(e, 'S')

		dfield = {ij:0 for ij in target}
		q = deque(target)
		while q:
			i,j = q.pop()
			for (ip,jp) in [(i-1,j), (i+1,j), (i,j-1), (i,j+1)]:
				if (ip,jp) not in dfield and e[ip][jp] != '#':
					dfield[(ip,jp)] = dfield[(i,j)] + 1
					q.appendleft((ip,jp))
		h = lambda state,target: max(dfield[ij] for ij in state)

		q = [(0 + h(curr, target), curr)] # cost+h
		#print(curr, target)
		#print(q)
		while q:
			hv, curr = heapq.heappop(q)
			#print(hv,costs[curr],  len(q))

			cop = [[v for v in row] for row in e]
			for i,j in curr:
				cop[i][j] = 'X'
			#print('\n'+'\n'.join(''.join(row) for row in cop)+'\n')

			for (di,dj) in [(-1,0), (1,0), (0,-1), (0,1)]:
				new = []
				for i,j in curr:
					ip,jp = i+di,j+dj
					if e[ip][jp] == '#':
						ip,jp = i,j
						# dont need to worry about robot-robot collisions
					new.append((ip,jp))
				new = tuple(sorted(new, key=lambda x:x[-1]))
				if new == target:
					#print(costs[curr] + 1)
					return costs[curr] + 1
				if new not in costs or costs[new] > costs[curr] + 1:
					costs[new]= costs[curr] + 1
					heapq.heappush(q, (costs[new] + h(new, target), new)) # h(new, target)
		return -1

	sol = 1
	for e in entries:
		sol *= search(e)
		#print('solved')
		
	return sol


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

