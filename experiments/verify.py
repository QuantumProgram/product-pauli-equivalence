"""Exact finite checks for program equivalence using product Pauli probes.

Run with Python 3.10+ from any directory. The only output file is results/checks.json.
The channel checks compare output density matrices through their differing entries.
"""
from collections import Counter, deque
from itertools import permutations, product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ABSENT = -1
# i^0, i^1, i^2, i^3 are the four nonzero relative amplitudes.
# Each state may omit a common normalization.
LOCAL_RAYS = (
    (0, ABSENT), (ABSENT, 0), (0, 0), (0, 2), (0, 1), (0, 3)
)


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def benchmark_minimum(n):
    return 5**n - 1


def canonical(phases):
    offset = next(x for x in phases if x != ABSENT)
    return tuple(ABSENT if x == ABSENT else (x - offset) % 4 for x in phases)


def stimuli(n):
    for factors in product(LOCAL_RAYS, repeat=n):
        phases = []
        for x in range(1 << n):
            phase = 0
            for wire, local in enumerate(factors):
                factor = local[(x >> wire) & 1]
                if factor == ABSENT:
                    phase = ABSENT
                    break
                phase = (phase + factor) % 4
            phases.append(phase)
        yield canonical(phases)


def monomial_output(ray, permutation, powers):
    """Apply |x> -> i^powers[x] |permutation[x]> and remove the common phase."""
    result = [ABSENT] * len(ray)
    for x, phase in enumerate(ray):
        if phase != ABSENT:
            result[permutation[x]] = (phase + powers[x]) % 4
    return canonical(result)


def direct_witnesses():
    rows = []
    for n in range(1, 6):
        size = 1 << n
        identity = tuple(range(size))
        reflection = (2,) + (0,) * (size - 1)
        # Exchange |0> and |1>, i.e. X on wire 0 conditional on all other bits zero.
        controlled_x = (1, 0) + identity[2:]
        counts = [0, 0]
        for ray in stimuli(n):
            counts[0] += monomial_output(ray, identity, reflection) != ray
            counts[1] += monomial_output(ray, controlled_x, (0,) * size) != ray
        require(counts == [benchmark_minimum(n)] * 2, 'Explicit witness count disagrees')
        rows.append(dict(qubits=n, total_rays=6**n, flip_one_basis_phase=counts[0],
                         controlled_x=counts[1]))
    return rows


def channel_witnesses():
    """Check marked dephasing and opposite preparations after an X-parity measurement."""
    rows = []
    # The real part of i^k. Our matrix-vector contractions need only integer
    # additions because normalization does not affect an equality test.
    real_phase = (1, 0, -1, 0)
    for n in range(1, 6):
        flip_all = (1 << n) - 1
        dephasing_count = 0
        parity_count = 0
        for ray in stimuli(n):
            # Dephasing |0...0> erases all off-diagonal entries incident on it.
            dephasing_count += ray[0] != ABSENT and any(p != ABSENT for p in ray[1:])
            # X on every qubit sends basis word j to its bitwise complement.
            overlap = sum(real_phase[(p - ray[j ^ flip_all]) % 4]
                          for j, p in enumerate(ray)
                          if p != ABSENT and ray[j ^ flip_all] != ABSENT)
            parity_count += overlap != 0
        require(dephasing_count == benchmark_minimum(n), 'Marked dephasing count disagrees')
        require(parity_count == 2**n, 'Parity channel pair count disagrees')
        rows.append(dict(qubits=n, marked_dephasing_vs_identity=dephasing_count,
                         parity_measure_and_prepare_pair=parity_count))
    return rows


def monomial_groups():
    rows = []
    for n in (1, 2):
        rays = list(stimuli(n))
        width = 1 << n
        require(len(set(rays)) == 6**n, 'Duplicate rays in stimulus enumeration')
        histogram = Counter()
        for perm in permutations(range(width)):
            for rest in product(range(4), repeat=width - 1):
                # Fix the phase on input |0> to remove scalar copies of each unitary.
                powers = (0,) + rest
                detected = sum(monomial_output(ray, perm, powers) != ray for ray in rays)
                histogram[detected] += 1
        require(histogram.pop(0) == 1, 'Unexpected undetected projective monomial')
        require(min(histogram) == benchmark_minimum(n), 'Unexpected monomial minimum')
        rows.append(dict(qubits=n, nonidentity_projective_unitaries=sum(histogram.values()),
                         minimum_detected=min(histogram), minimizers=histogram[min(histogram)],
                         histogram={str(k): v for k, v in sorted(histogram.items())}))
    return rows


def subcube_weights(n):
    # 0 and 1 prescribe Z rays. 2 leaves that coordinate free in X or Y.
    subcubes = []
    for face in product((0, 1, 2), repeat=n):
        indices = [x for x in range(1 << n)
                   if all(bit == 2 or ((x >> i) & 1) == bit for i, bit in enumerate(face))]
        subcubes.append((sum(1 << x for x in indices), 4**face.count(2)))
    require(sum(weight for _, weight in subcubes) == 6**n, 'Subcube weights are incomplete')
    return subcubes


def boolean_diagonals():
    rows = []
    for n in range(1, 5):
        cube = subcube_weights(n)
        all_signs = (1 << (1 << n)) - 1
        histogram = Counter()
        # Ring of functions on the computational basis; f and its complement are
        # counted separately. Both constant functions represent scalar unitaries.
        for f in range(1, all_signs):
            detected = 0
            for mask, multiplicity in cube:
                intersection = mask & f
                if intersection and intersection != mask:
                    detected += multiplicity
            histogram[detected] += 1
        require(min(histogram) == benchmark_minimum(n), 'Unexpected Boolean phase minimum')
        require(sum(histogram.values()) == all_signs - 1, 'Missing Boolean functions')
        rows.append(dict(qubits=n, nonconstant_sign_functions=sum(histogram.values()),
                         minimum_detected=min(histogram), minimizers=histogram[min(histogram)],
                         distinct_detection_counts=len(histogram)))
    return rows


def matching_and_cover(edges, n_right):
    """Find a bipartite matching and an equal-size covering set; verify both."""
    n_left = len(edges)
    left = [-1] * n_left
    right = [-1] * n_right
    while True:
        distance = [-1] * n_left
        queue = deque(i for i, match in enumerate(left) if match < 0)
        for i in queue:
            distance[i] = 0
        while queue:
            i = queue.popleft()
            for j in edges[i]:
                m = right[j]
                if m >= 0 and distance[m] < 0:
                    distance[m] = distance[i] + 1
                    queue.append(m)

        def augment(i):
            for j in edges[i]:
                m = right[j]
                if m < 0 or (distance[m] == distance[i] + 1 and augment(m)):
                    left[i], right[j] = j, i
                    return True
            distance[i] = -1
            return False

        if not sum(augment(i) for i in range(n_left) if left[i] < 0):
            break

    # Alternating reachability from unmatched left vertices supplies a cover.
    seen_left = {i for i in range(n_left) if left[i] < 0}
    seen_right = set()
    queue = deque(seen_left)
    while queue:
        i = queue.popleft()
        for j in edges[i]:
            if j != left[i] and j not in seen_right:
                seen_right.add(j)
                m = right[j]
                if m >= 0 and m not in seen_left:
                    seen_left.add(m)
                    queue.append(m)
    size = sum(j >= 0 for j in left)
    require(all(j < 0 or (j in edges[i] and right[j] == i)
                for i, j in enumerate(left)), 'Invalid matching')
    require(all(i not in seen_left or j in seen_right
                for i, row in enumerate(edges) for j in row), 'Invalid vertex cover')
    require(n_left - len(seen_left) + len(seen_right) == size,
            'Matching size differs from vertex cover size')
    return size


def cross_agreement():
    """Both families are nonempty. Each cross-pair must agree in a coordinate."""
    rows = []
    for q in (2, 3, 4, 6):
        for n in range(1, 5):
            words = list(product(range(q), repeat=n))
            optima = []
            # Relabeling letters independently in each coordinate and permuting
            # coordinates reduces any selected left/right pair to this form.
            for matches in range(1, n + 1):
                left_pivot = (0,) * n
                right_pivot = (0,) * matches + (1,) * (n - matches)
                left = [u for u in words if any(x == y for x, y in zip(u, right_pivot))]
                right = [v for v in words if any(x == y for x, y in zip(v, left_pivot))]
                # The two forced pivots are isolated in this induced graph.
                edges = [[j for j, v in enumerate(right) if all(x != y for x, y in zip(u, v))]
                         for u in left]
                match_size = matching_and_cover(edges, len(right))
                optima.append(len(left) + len(right) - match_size)
            maximum = max(optima)
            require(maximum == q**n - (q - 1)**n + 1, 'Unexpected cross-agreement maximum')
            rows.append(dict(alphabet=q, coordinates=n, maximum_sum=maximum,
                             by_number_of_matching_pivot_coordinates=optima))
    return rows


def main():
    report = dict(
        model='Uniform product of six single-qubit Pauli eigenrays; exact output density comparison.',
        boolean_phase_classes=boolean_diagonals(),
        fourth_root_monomial_classes=monomial_groups(),
        explicit_witnesses=direct_witnesses(),
        channel_witnesses=channel_witnesses(),
        nonempty_cross_agreeing_families=cross_agreement(),
    )
    output = ROOT / 'results/checks.json'
    output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(f'Exact finite checks passed. Report: {output}')


if __name__ == '__main__':
    main()
