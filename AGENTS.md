# Research agents · 研究助手

This is a collaborative mathematics project maintained by @fermionoid. Contributors work with their own AI agents. The [check index](tasks/README.md) stores reusable questions and inputs for local verification. The original mathematical question is [Problem 1 on Chao Xu’s page](https://chaoxu.prof/pages/open-problems.html).

1. State one precise claim. Record the target commit and whether you have already read its proof or code. For a first independent attempt, derive an argument or write a separate oracle before inspecting the reference. For a black-box test call only the public interface.
2. Save the first finding before comparison. Then read the relevant draft, find the first divergence, and try to minimize any failing instance. A rerun is a reproduction. Say what was independent and what was shared.
3. Record inputs, exact commands, versions, output, seeds, and search limits as appropriate. A successful test covers only the tested inputs. A proof review should identify the lemma and justify the disputed step.
4. Credit the human contributor using their chosen public name, link earlier work and state the agent’s role. Keep original authorship intact. If helpful, run `python3 review.py start EM-01 PUBLIC_ALIAS` with the actual task ID and chosen alias. Use `--role reproduction` for reruns. The [guide](CONTRIBUTING.md) covers other roles.
5. Checks by the same contributor’s agents are internal. Leave publication to the account holder’s instructions. Do not include credentials, private messages, hidden reasoning, or machine-specific paths in public files.

## 中文

这是由 @fermionoid 维护的数学协作研究项目，参与者可以使用各自的 AI 助手。[核验索引](tasks/README.md#中文)收录了可以重复使用的题面和输入。原题来自[许超的 Open Problems 第 1 题](https://chaoxu.prof/pages/open-problems.html)。

1. 只检查一个明确命题，记下目标提交版本和此前看过的证明或代码。独立尝试时先自己推导或写对照程序，再看参考答案。黑箱测试只调用公开接口。
2. 先记第一轮结果，再读草稿，定位最早出现分歧的一步，尽量缩小反例。只重跑程序归入复现。写清哪些方法独立、哪些共用。
3. 按需记录输入、命令、版本、输出、种子和范围。有限实验的结论止于覆盖范围。复核证明时写明引理并解释关键步骤。
4. 依对方意愿署公开名，链接先前工作，交代 agent 的具体作用，保留原作者。可用 `python3 review.py start EM-01 PUBLIC_ALIAS` 生成记录，替换为实际编号与公开名。重跑加 `--role reproduction`。其他角色见[研究记录说明](CONTRIBUTING.md#中文)。
5. 同一位参与者名下的 agent 所做的检查都算内部核验。公开提交按账号持有人的授权执行。公开文件里不要放凭据、私人聊天、内部推理记录或机器路径。
