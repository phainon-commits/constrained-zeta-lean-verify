"""Recompute the two modular rank tables of Volume 9, Theorem Huang 1.

The integer numerators and common denominators come from cases[].exact.
period_matrix in cone.json. Its SHA-256 is
e7cc840bfea56a708eb4ea405e5b9c3176c30813289522398bffaa05288d172b.
Use the numerators directly in equations (4)-(6) of the Di manuscript
(地-同步曲线的代数半径与最低十六阶方程.md, SHA-256
49c22029de62dc7c138c6aa59313039b80a65d16bec1e6f457d12e058f5fc961).
The common denominator is absorbed in the choice of endpoint basis.

The expected table and pivot ordering come from section 4 of the Huang
manuscript (黄-十六阶和十八阶方程的完整次数曲线.md, SHA-256
8d9b9c4295990d00d7f5b30c5005206d3841fff2a0610f014afcdee94e0fef07).
The calculation needs no files besides this script.
"""

import json
from dataclasses import asdict, dataclass, replace
from math import isqrt
from time import perf_counter
import argparse


PRIME = 65521
SQRT5 = 12017
STATE_COUNT = 16

# For N=5, the analytic frequency is N/2 = 5/2.
PERIOD_NUMERATORS = {
    3: (
        ((0, 0), (160736889003264000, 0), (0, 0),
         (123416348134464000, 0), (0, 0), (0, 0)),
        ((442001269783019520, 0), (147707076896064000, 0), (3645150604797542400, 0),
         (184486415000832000, 0), (1902949923323904000, 0), (-49777768052490240, 0)),
        ((-722098991968284672, 0), (-721641948518736000, 0), (-5279099893808025600, 0),
         (-650041109424504000, 0), (-2651928659580928000, 0), (-21317124220729344, 0)),
        ((-188860832922746880, 0), (-50119620717600000, 0), (-1243627414693171200, 0),
         (15471770646150000, 0), (-827257308169420800, 0), (12437187031664640, 0)),
        ((153483457850376192, 0), (58057537765500000, 0), (1353123957964308480, 0),
         (-4095129895959375, 0), (777928984764088320, 0), (-2581868468035584, 0)),
    ),
    5: (
        ((0, 0), (5117658379822163750400, 1862490803753432563200), (0, 0),
         (3235969268014243924800, -954444637757776536000), (0, 0), (0, 0)),
        ((-5783783646164040437760, 30991108065083855861760),
         (19418833409576886936000, -1462323959491022712000),
         (202768943076796346127360, 156277263335510789821440),
         (28943881231150260018000, -3351848505460790958000),
         (229178426389109201571840, 8301239262737714442240),
         (-4584997483976795816448, -1073579944371591154176)),
        ((-205179220017861348349440, 45877186977968422863360),
         (-98048356879359867120000, 20352478157600057280000),
         (-1557365545780696872288000, 286780887903375312480000),
         (-82002957301980163653750, 16104508446961535501250),
         (-764982626056737672806400, 140247776318892751411200),
         (13269156034261352400000, -2834434316693571984000)),
        ((88146067033753344000000, -45710557746632755200000),
         (-12853438763114250000000, 4154253457016250000000),
         (42297204890324160000000, -52391200599815616000000),
         (-1905392770207171875000, 1206862356590296875000),
         (-218784443302172160000000, 84564769878457344000000),
         (-622063808680608000000, 988611132224620800000)),
        ((85692019097345310720000, -30536989843918602240000),
         (13431491442632812500000, -4750670953054687500000),
         (664505111615870361600000, -228255213652155187200000),
         (4744073145245888671875, -1473410799261474609375),
         (357315978769172070400000, -117784011511442636800000),
         (-3909068100000000000000, 1262539535040000000000)),
    ),
}
PERIOD_DENOMINATORS = {3: 8603217100800000000, 5: 1376773520898392064000000}


@dataclass(frozen=True)
class Expected:
    order: int
    degree: int
    rank: int
    product3: int
    product5: int


EXPECTED = (
    Expected(16, 20, 357, 43364, 17811),
    Expected(17, 14, 270, 50019, 53595),
    Expected(18, 10, 209, 15308, 58349),
    Expected(19, 9, 200, 58937, 26344),
    Expected(20, 8, 189, 43097, 9594),
    Expected(21, 7, 176, 11593, 32437),
    Expected(22, 6, 161, 8442, 37252),
    Expected(23, 5, 144, 52521, 64720),
)


@dataclass(frozen=True)
class Result:
    rank: int
    pivot_product: int
    columns: int
    nonzero_columns: int
    nonzero_entries: int
    reductions: int
    coefficient_updates: int
    normalized_entries: int


class CertificateError(ValueError):
    pass


def derivative_rows(n: int, max_order: int) -> list[list[list[int]]]:
    # Each polynomial row is stored as ascending powers, with 16 entries per power.
    b = 3 * pow(4, -1, PRIME) % PRIME
    radius = 5 * pow(4, -1, PRIME) % PRIME
    period = [
        [(u + SQRT5 * v) * 4**j * radius**(j % 2) % PRIME
         for j, (u, v) in enumerate(reversed(row))]
        for row in PERIOD_NUMERATORS[n]
    ]
    endpoint_vectors = [
        [sign * row[j] for row in period for sign in (1, -1)]
        for j in range(6)
    ]

    def differentiate(poly):
        output = [[0] * STATE_COUNT for _ in range(len(poly) + 1)]
        for degree, coefficients in enumerate(poly):
            constant, linear = output[degree], output[degree + 1]
            for col, value in enumerate(coefficients):
                linear[col] -= degree * value
            for j in (1, 3, 5):
                h, dh = coefficients[j - 1], coefficients[j]
                constant[j - 1] -= dh
                constant[j] += h
                linear[j] -= dh
                for col, endpoint in enumerate(endpoint_vectors[j], start=6):
                    linear[col] += dh * endpoint
            for col in range(6, STATE_COUNT, 2):
                constant[col] += b * coefficients[col]
                constant[col + 1] -= b * coefficients[col + 1]
        return [[x % PRIME for x in row] for row in output]

    initial = [[0] * STATE_COUNT for _ in range(7)]
    for j in range(6):
        if j % 2:
            term = [[int(col == j - 1) for col in range(STATE_COUNT)]]
        else:
            term = [[0] * STATE_COUNT, [0] * 6 + endpoint_vectors[j]]
        for _ in range((j + 1) // 2):
            twice = differentiate(differentiate(term))
            for power, row in enumerate(term):
                twice[power] = [(x + y) % PRIME for x, y in zip(twice[power], row)]
            term = twice
        for power, row in enumerate(term):
            initial[power] = [(x + y) % PRIME for x, y in zip(initial[power], row)]

    rows = [initial]
    for _ in range(max_order):
        rows.append(differentiate(rows[-1]))
    for row in rows:
        while len(row) > 1 and not any(row[-1]):
            row.pop()
    return rows


def shifted_matrix(rows: list[list[list[int]]], order: int, degree: int) -> list[list[int]]:
    powers = [sum(row, []) for row in rows[:order + 1]]
    width = STATE_COUNT * degree + max(map(len, powers))
    return [
        [0] * (STATE_COUNT * shift) + coeffs + [0] * (width - STATE_COUNT * shift - len(coeffs))
        for shift in range(degree + 1)
        for coeffs in powers
    ]


def eliminate(matrix: list[list[int]]) -> Result:
    """Use reverse column order and process rows in (shift, derivative) order."""
    width = len(matrix[0])
    basis = [None] * width
    rank = reductions = updates = normalized = 0
    product = 1
    for original in matrix:
        row = original.copy()
        for col in range(width - 1, -1, -1):
            value = row[col]
            if value == 0:
                continue
            known = basis[col]
            if known is None:
                inverse = pow(value, -1, PRIME)
                basis[col] = [(i, x * inverse % PRIME) for i, x in enumerate(row[:col]) if x]
                rank += 1
                product = product * value % PRIME
                normalized += len(basis[col]) + 1
                break
            reductions += 1
            updates += len(known) + 1
            row[col] = 0
            for i, coefficient in known:
                row[i] = (row[i] - value * coefficient) % PRIME
    return Result(
        rank,
        product,
        width,
        sum(any(column) for column in zip(*matrix)),
        sum(value != 0 for row in matrix for value in row),
        reductions,
        updates,
        normalized,
    )


def check(n: int, expected: Expected, matrix: list[list[int]]) -> Result:
    result = eliminate(matrix)
    required_rank = (expected.order + 1) * (expected.degree + 1)
    if result.rank != required_rank or result.rank != expected.rank:
        raise CertificateError(f"rank {result.rank}, expected {expected.rank}")
    proposed = expected.product3 if n == 3 else expected.product5
    if result.pivot_product != proposed:
        raise CertificateError(f"pivot product {result.pivot_product}, expected {proposed}")
    return result


def require_rejection(n, expected, matrix, kind):
    try:
        check(n, expected, matrix)
    except CertificateError as error:
        if str(error).startswith(kind + " "):
            return str(error)
        raise
    raise CertificateError(f"incorrectly accepted a corrupted {kind} certificate")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="print the check results as JSON")
    args = parser.parse_args()
    start = perf_counter()
    if any(PRIME % d == 0 for d in range(2, isqrt(PRIME) + 1)) or SQRT5**2 % PRIME != 5:
        raise CertificateError("invalid finite-field parameters")

    if any(denominator % PRIME == 0 for denominator in PERIOD_DENOMINATORS.values()):
        raise CertificateError("period denominator is zero in the finite field")

    checks = []
    negative = []
    for n in PERIOD_NUMERATORS:
        rows = derivative_rows(n, max(item.order for item in EXPECTED))
        for expected in EXPECTED:
            matrix = shifted_matrix(rows, expected.order, expected.degree)
            result = check(n, expected, matrix)
            checks.append({"N": n, "order": expected.order, "degree": expected.degree, **asdict(result)})

        negative_case = EXPECTED[-1]
        negative_matrix = shifted_matrix(rows, negative_case.order, negative_case.degree)
        forged = replace(negative_case, product3=1, product5=1)
        error = require_rejection(n, forged, negative_matrix, "pivot product")
        negative.append({"N": n, "mutation": "pivot product replaced with 1", "error": error})
        duplicate = negative_matrix[:-1] + [negative_matrix[0].copy()]
        error = require_rejection(n, negative_case, duplicate, "rank")
        negative.append({"N": n, "mutation": "last matrix row replaced with first", "error": error})

    elapsed = round(perf_counter() - start, 3)
    if args.json:
        print(json.dumps({"prime": PRIME, "sqrt5": SQRT5, "checks": checks,
                          "negative": negative, "elapsed_seconds": elapsed}, indent=2))
    else:
        for row in checks:
            print(" ".join(f"{key}={value}" for key, value in row.items()))
        for row in negative:
            print(f"N={row['N']}: rejected {row['mutation']} ({row['error']})")
        print(f"{len(checks)} matrices and {len(negative)} negative checks passed in {elapsed}s")


if __name__ == "__main__":
    main()
