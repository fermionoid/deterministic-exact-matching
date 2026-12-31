#!/usr/bin/env python3
"""用 Python 3 标准库核验完全二分图上的行列式反例。

运行 python3 verify_matching.py
行列均从 0 开始。B 是蓝边，R 是红边。参见
https://arxiv.org/pdf/2604.01571v3 第 3–4 页，定理 1.2（该文已撤回）。

每个元组第 k 项是 lambda^k 的整数系数。完整枚举直接在 K_{10,10} 上
进行，不使用分块行列式恒等式。另做局部计算，以便对照手算。
"""
from itertools import permutations
from math import factorial

A = ("RRBRB", "BBRRR", "BRBBR", "BBRRR", "RRBRB")
B = ("RRBBB", "BBRRR", "RBBBB", "BBRRR", "RRBBB")
GRAPH = tuple(row + "RRRRR" for row in A) + tuple("RRRRR" + row for row in B)


def multiply_linear(coeffs, shift):
    """乘以 (lambda + shift)，按升幂返回。"""
    return [shift * a + b for a, b in zip(coeffs + [0], [0] + coeffs)]


def expand(graph, target):
    """逐个检查所有排列，返回匹配数、带符号的系数向量和一个见证。"""
    n = len(graph)
    total = [0] * (1 + n * (n - 1) // 2)
    count = 0
    witness = None
    for perm in permutations(range(n)):
        red = 0
        for i, j in enumerate(perm):
            red += graph[i][j] == "R"
            if red > target:
                break
        if red != target:
            continue
        count += 1
        if witness is None:
            witness = perm
        inversions = sum(a > b for k, a in enumerate(perm) for b in perm[k+1:])
        term = [(-1) ** inversions]
        for i, j in enumerate(perm):
            for _ in range(j):
                term = multiply_linear(term, i)
        total = [a + b for a, b in zip(total, term)]
    return count, tuple(total), witness


def product(scalar, exponents):
    """构造 scalar 乘以各 (lambda+i)^exponents[i]，补到 10 次。"""
    p = [scalar]
    for i, exponent in enumerate(exponents):
        for _ in range(exponent):
            p = multiply_linear(p, i)
    return tuple(p + [0] * (11 - len(p)))


def require(condition, label):
    if not condition:
        raise ValueError("核验失败，" + label)


def main():
    require(len(GRAPH) == 10 and all(len(row) == 10 and set(row) <= {"B", "R"}
                                    for row in GRAPH), "图的大小或颜色有误")
    print("完全二分图的颜色矩阵")
    print(*GRAPH, sep="\n")
    count, coeffs, witness = expand(GRAPH, 1)
    require(count == 144 and coeffs == (0,) * 46, "全图计数或多项式不符")
    print(f"检查 {factorial(10)} 个排列，恰含一条红边的完美匹配共 {count} 个。")
    print("一个见证（每行对应的列号，从 0 开始）", witness)
    print("一次红边项的 46 个整数系数（从常数项到 45 次项）", coeffs)

    for name, block, counts, scalars, powers in (
        ("A", A, (4, 8), (-16, -24), (2, 0, 4, 0, 2)),
        ("B", B, (12, 12), (-32, 48), (2, 0, 2, 0, 2)),
    ):
        for k in (0, 1):
            number, coeff, _ = expand(block, k)
            require(number == counts[k], f"{name} 的局部计数不符")
            require(coeff == product(scalars[k], powers), f"{name} 的行列式因式不符")
            print(f"{name} 块，{k} 条红边，匹配数为 {number}，系数为", coeff)
    print("全部核验通过。")


if __name__ == "__main__":
    main()

