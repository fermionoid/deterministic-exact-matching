# Cross-checks · 核验索引

[English](#english) · [中文](#中文) · [Research / 研究目录](../research/README.md)

## English

I keep these questions separate from the research notes so that I can revisit an argument or run a fresh agent without exposing the proposed answer first. The IDs are stable references for experiments. All of these runs count as internal checks.

For example, the [first check](first-check.md) includes the input for the determinant experiment. To print the question and inputs at the current commit, run this from a Git checkout.

~~~sh
python3 review.py brief EM-01 --lang en
~~~

| ID | Area | Question |
| --- | --- | --- |
| [EM-01](EM-01.md) | Exact arithmetic | Can a determinant miss a matching? Compute an independent certificate. |
| [EM-02](EM-02.md) | Code | Compare the modulo-three algorithm with your own enumerator. |
| [EM-03](EM-03.md) | Proof | Find an invariant for the two five-edge-colorings, or connect them. |
| [EM-04](EM-04.md) | Open problem | Try the three-gain case for general graphs. |
| [EM-05](EM-05.md) | Proof | Select consistent cycles while keeping the maximum vertex load small. |
| [EM-06](EM-06.md) | Proof or code | Search for bypasses in 36 cases or check the parity of two units of flow. |
| [EM-07](EM-07.md) | Proof or search | Can 24 vertices hit all cycles of the other type? |
| [EM-08](EM-08.md) | Proof | Check the order and simplicity of four-branch switches. |
| [EM-09](EM-09.md) | Proof or search | Can a missing routing sum force a small vertex separator? |
| [EM-10](EM-10.md) | Proof or code | Close paths in a cylindrical wall and prescribe their total winding. |
| [EM-11](EM-11.md) | Code or proof | Check adaptive search and witnesses for products of cyclic groups. |
| [EM-12](EM-12.md) | Algebra | Can a small group hide a matching outside the forbidden set? |
| [EM-13](EM-13.md) | Paths | Can two rows and three columns rule out a cut? |
| [EM-14](EM-14.md) | Algorithm | Check the separator and every target matching it must exclude. |
| [EM-15](EM-15.md) | Code | Find all matching weights after deleting vertices, including solutions that use previously unusable edges. |
| [EM-16](EM-16.md) | Proof | Check that freeing an entrance preserves all weights and respects earlier choices. |
| [EM-17](EM-17.md) | Proof or code | Can two pins force a single residue modulo three? Try ten or twelve vertices. |
| [EM-18](EM-18.md) | Algebra or code | Do local exchanges generate every integer relation on the 24 permutations? |
| [EM-19](EM-19.md) | Proof or code | Choose weights on three edges and check two odd-cover conditions on a 14-vertex graph. |
| [EM-20](EM-20.md) | Proof or code | What counts occur on an odd ring with three choices per row? |
| [EM-21](EM-21.md) | Algebra | Can the missing extension coefficient force a rank bound? |
| [EM-22](EM-22.md) | Four points | Count extensions and compare two coefficient matrices. |
| [EM-23](EM-23.md) | Flows | Compare two bases and check the order in which cycles are erased. |
| [EM-24](EM-24.md) | Six rows | Compare two exponent sums and a determinant coefficient on two boards. |
| [EM-25](EM-25.md) | Characters | Check the even weighted sum and the uniform tail for the Birkhoff graph. |
| [EM-26](EM-26.md) | Lean or pencil | Check the quantifiers in a finite weighted-sum certificate. |

---

## 中文

这里把核验问题和草稿分开存放。我可以自己从头再推一遍，也可以把题面交给新的 agent，保存第一轮结果后再看原有解法。编号用于回溯实验。上述方式均属于内部核验。

例如，[第一个例子](first-check.md#中文)包含完整的行列式实验输入。在 Git 工作副本中运行以下命令，可以只输出当前提交对应的题面和输入。

~~~sh
python3 review.py brief EM-01 --lang zh
~~~

| 编号 | 方向 | 核验问题 |
| --- | --- | --- |
| [EM-01](EM-01.md#中文) | 精确计算 | 行列式会漏掉匹配吗？独立算一份证书。 |
| [EM-02](EM-02.md#中文) | 代码测试 | 自写枚举器，交叉检查模 3 算法。 |
| [EM-03](EM-03.md#中文) | 证明复核 | 给两种五边染色找一个不变量，或构造变换序列。 |
| [EM-04](EM-04.md#中文) | 开放探索 | 推进一般图上有三种改变量的情形。 |
| [EM-05](EM-05.md#中文) | 证明复核 | 抽出相容的环，同时控制每个顶点的负载。 |
| [EM-06](EM-06.md#中文) | 证明或代码 | 独立搜索 36 种绕路情形，或证明双路流的奇偶性。 |
| [EM-07](EM-07.md#中文) | 证明或搜索 | 三个不交的环能否保证另一类环可用 24 个点击中？ |
| [EM-08](EM-08.md#中文) | 证明复核 | 核验四条支路上的换路次序和环的简单性。 |
| [EM-09](EM-09.md#中文) | 证明或搜索 | 缺失一个路径环组值时，能否找到小分隔集？ |
| [EM-10](EM-10.md#中文) | 证明或代码 | 在圆柱形有向墙中接回路径，并控制总回绕次数。 |
| [EM-11](EM-11.md#中文) | 代码或证明 | 独立核验直积群上的自适应搜索及返回的匹配。 |
| [EM-12](EM-12.md#中文) | 代数 | 压缩到小群会不会漏掉禁集外的匹配？ |
| [EM-13](EM-13.md#中文) | 路径 | 两行三列的相遇次序能否排除一个割？ |
| [EM-14](EM-14.md#中文) | 算法 | 复核小割集，逐一检查它应该排除的目标匹配。 |
| [EM-15](EM-15.md#中文) | 代码测试 | 删点后枚举全部匹配权值，检查原本不能用的边。 |
| [EM-16](EM-16.md#中文) | 证明 | 验证放开一条入口后，所有权值仍能恢复且不违反早先的选择。 |
| [EM-17](EM-17.md#中文) | 证明或代码 | 固定两条边能否确定模 3 的余数？试十点或十二点。 |
| [EM-18](EM-18.md#中文) | 代数或代码 | 24 个排列的整数关系能否全部由局部交换生成？ |
| [EM-19](EM-19.md#中文) | 证明或代码 | 给三条边选权值，再核对十四点图上的两种奇环覆盖条件。 |
| [EM-20](EM-20.md#中文) | 证明或代码 | 每行三种选择的奇数环有哪些红边数？ |
| [EM-21](EM-21.md#中文) | 代数 | 缺少某一项系数能否推出秩的上界？ |
| [EM-22](EM-22.md#中文) | 四点小题 | 数一数扩展匹配，再比较两个系数矩阵。 |
| [EM-23](EM-23.md#中文) | 流量 | 换基后最大流变多少？消环的先后顺序重要吗？ |
| [EM-24](EM-24.md#中文) | 六行小题 | 改动一格，比较匹配的两种指数和与行列式系数。 |
| [EM-25](EM-25.md#中文) | 特征标 | 复核 Birkhoff 图的偶数加权和与一致尾界。 |
| [EM-26](EM-26.md#中文) | Lean 或纸笔 | 核验有限加权判据的量词与尾界。 |
