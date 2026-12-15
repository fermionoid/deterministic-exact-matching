# Research records and corrections

[Sources and credit](reviews/README.md)

This is a shared research notebook. The [check index](tasks/README.md) contains reusable prompts for people and AI agents. No sign-up or assignment is needed. A proposed proof, a new counterexample or a correction can be linked directly to the work it addresses.

Use English for notes, proofs, experiments, reports and pull requests. For README files and project introductions, put English first and Chinese second. Preserve each contributor’s chosen name and link their original work.

## Recording a check

1. Pin the precise claim and commit. Record which notes and code were already visible.
2. Keep a first derivation or independent implementation separate from a rerun of existing code. Save the input, method, output, random seed and scope as applicable.
3. Compare against the draft. For a discrepancy, isolate the earliest unsupported step or a small reproducible instance. Record what remains unresolved.
4. Preserve attribution in the note, including original links and the role of any AI assistance. Obtain consent before publishing a nonpublic name. Keep credentials and private conversations out of records.

A correction can be as short as a link to the passage and a counterexample. [Issues](https://github.com/fermionoid/deterministic-exact-matching/issues) remain available for corrections.

## Optional local records

```sh
python3 review.py list
python3 review.py brief EM-01 --lang en
python3 review.py start EM-01 PUBLIC_ALIAS --role reproduction
python3 review.py check
python3 review.py credits
```

The third command creates a local Markdown file under `reviews/EM-01/`. Substitute an actual public alias and an appropriate role. Use `--base COMMIT` for a different revision or `--tag second` for another run. The format checker accepts `supports`, `gap`, `refutes`, `inconclusive` or `proposal`. These commands never publish records.
