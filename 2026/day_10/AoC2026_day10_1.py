"""
Solution to Advent of Code 2026 day 10 part 1

Solved using Dijkstra's algorithm on each robot at a time since it turns out they are all isolated from eachother.
"""
import time
import sys

# tools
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
		]))
	def state2(e, t):
		return [tuple([v]) for v in state(e, t)]

	def h(state, target):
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
		target = state2(e, 'S')
		q = [(0,curr)] # cost+h
		while q:
			#print(len(q))
			_, curr = heapq.heappop(q)
			for index,(i,j) in enumerate(curr):
				for (ip,jp) in [(i-1,j), (i+1,j), (i,j-1), (i,j+1)]:
					if e[ip][jp] == '#' or (ip,jp) in curr:
						continue
					new = list(curr)
					new[index] = (ip,jp)
					new = tuple(sorted(new))
					if new in target:
						return costs[curr] + 1
					if new not in costs:
						costs[new]= costs[curr] + 1
						heapq.heappush(q, (costs[new], new)) # h(new, target)
		return -1

	def search2(e):
		sol = 0
		indices = state(e, '@')
		for i,j in indices:
			e[i][j] = '.'
		for i,j in indices:
			e[i][j] = '@'
			#print('\n'+'\n'.join(''.join(row) for row in e)+'\n')
			sol += search(e)
			e[i][j] = '.'
		return sol

	sol = 1
	for e in entries:
		sol *= search2(e)
		
	return sol


if __name__ == "__main__":
	input_file = sys.argv[1] if len(sys.argv)>1 else 'input.txt'
	start = time.time()
	answer = solution(input_file)
	solution_time = time.time() - start
	print(f"- **Answer**: {answer}")
	print(f"- **Timing**: {solution_time}")

