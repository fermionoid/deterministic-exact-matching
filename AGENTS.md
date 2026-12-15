# Research agents

This is a collaborative mathematics project maintained by @fermionoid. Contributors work with their own AI agents. The [check index](tasks/README.md) stores reusable questions and inputs for local verification. The original mathematical question is [Problem 1 on Chao Xu’s page](https://chaoxu.prof/pages/open-problems.html).

1. State one precise claim. Record the target commit and whether you have already read its proof or code. For a first independent attempt, derive an argument or write a separate oracle before inspecting the reference. For a black-box test call only the public interface.
2. Save the first finding before comparison. Then read the relevant draft, find the first divergence, and try to minimize any failing instance. A rerun is a reproduction. Say what was independent and what was shared.
3. Record inputs, exact commands, versions, output, seeds, and search limits as appropriate. A successful test covers only the tested inputs. A proof review should identify the lemma and justify the disputed step.
4. Credit the human contributor using their chosen public name, link earlier work and state the agent’s role. Keep original authorship intact. If helpful, run `python3 review.py start EM-01 PUBLIC_ALIAS` with the actual task ID and chosen alias. Use `--role reproduction` for reruns. The [guide](CONTRIBUTING.md) covers other roles.
5. Checks by the same contributor’s agents are internal. Leave publication to the account holder’s instructions. Do not include credentials, private messages, hidden reasoning, or machine-specific paths in public files.
6. Use English first and Chinese second in README files and project introductions. Write research notes, proofs, check questions, reports, code documentation and templates in English. Keep contributor names, citations and source links intact.
