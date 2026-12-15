# Research records and corrections · 研究记录与更正

[English](#english) · [中文](#中文) · [Sources / 来源与署名](reviews/README.md)

## English

This is a shared research notebook. The [check index](tasks/README.md) contains reusable prompts for people and AI agents. No sign-up or assignment is needed. A proposed proof, a new counterexample or a correction can be linked directly to the work it addresses.

### Recording a check

1. Pin the precise claim and commit. Record which notes and code were already visible.
2. Keep a first derivation or independent implementation separate from a rerun of existing code. Save the input, method, output, random seed and scope as applicable.
3. Compare against the draft. For a discrepancy, isolate the earliest unsupported step or a small reproducible instance. Record what remains unresolved.
4. Preserve attribution in the note, including original links and the role of any AI assistance. Obtain consent before publishing a nonpublic name. Keep credentials and private conversations out of records.

A correction can be as short as a link to the passage and a counterexample. [Issues](https://github.com/fermionoid/deterministic-exact-matching/issues) remain available for corrections.

### Optional local records

```sh
python3 review.py list
python3 review.py brief EM-01 --lang en
python3 review.py start EM-01 PUBLIC_ALIAS --role reproduction
python3 review.py check
python3 review.py credits
```

The third command creates a local Markdown file under `reviews/EM-01/`. Substitute an actual public alias and an appropriate role. Use `--base COMMIT` for a different revision or `--tag second` for another run. The format checker accepts `supports`, `gap`, `refutes`, `inconclusive` or `proposal`. These commands never publish records.

---

## 中文

这是一份共用的研究笔记。[核验索引](tasks/README.md#中文)里的问题可以自己做，也可以交给 agent，无需报名或认领。有新的证明、反例或更正时，直接标明对应的原稿和命题即可。

### 怎样记录一次核验

1. 标明具体命题、提交版本和事先看过的材料。
2. 分开记录自己推导、另写程序和重跑已有代码。按需保留输入、方法、输出、随机种子与覆盖范围。
3. 再对照原稿。若结论不同，定位第一处未获支持的推理，或把反例缩小到便于复现的规模，说明尚未解决的部分。
4. 在正文保留原始链接和贡献归属，说明 AI 的参与方式。使用尚未公开的姓名前须征得本人同意。记录不包含凭据或私人对话。

勘误可以只含段落链接和一个反例。[Issues](https://github.com/fermionoid/deterministic-exact-matching/issues) 保留作勘误入口。

### 可选的本地记录

```sh
python3 review.py list
python3 review.py brief EM-01 --lang zh
python3 review.py start EM-01 PUBLIC_ALIAS --role reproduction
python3 review.py check
python3 review.py credits
```

第三条命令会在 `reviews/EM-01/` 下建本地 Markdown 文件。使用时替换公开署名和角色。可用 `--base COMMIT` 指定版本，或用 `--tag second` 区分另一次核验。格式检查接受 `supports`、`gap`、`refutes`、`inconclusive` 和 `proposal`。这些命令都不会发布记录。
