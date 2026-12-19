# 首层区间与内核内存

2026-12-18 21:26 UTC。[位置预筛](partition-01/plan/stdout)和[联合相容性](partition-01/coupled/stdout)都能缩小后续核验量，但仍会留下较大的分支。选择不改变原判据的分批办法：保留 1,010 / 4,726 对，按 `grow left4 sites` 的顺序把 **275 / 747 份完整首层**划为相邻区间，各自检查所有尾层。若重复构造 `grow` 本身开销太大，则先按一处端口再分组。

1. 先取 [boundary-01](boundary-01/) 的相同定义与两个目标，单独测首层生成及小区间。命令由仓库根运行 `bash apaper/code/borrowed_depth/verification/limited.sh DIR 600 4096 bash -ec 'cd apaper/theory; lake env lean -j1 FILE'`（`FILE` 为外部临时路径）。先八线后九线。`FILE` 是旧生成文本从开头到 `theorem filters` 之前，在末尾加 `set_option Elab.async false`、首层总数判定、第一批至多八份首层上的原 `accepts` 判定和原命名空间结尾；留存实际文件。每次运行只允许一个 Lean 检查。按各批实际匹配对数和首层数双重限制选批宽；先验单批上限 120 对、32 个首层（单首层已超过则单列）。如小样本达到回收阈值，进一步切分或先缩小域。
2. 在 `apaper/theory/` 构建覆盖引理，再用原生成器作输入产生分批文本。先记录脚本和选择，再从仓库根按[分批协议](partition-protocol.md)做生成、重放、构建。覆盖引理须推出原 `dispatch ... = true`，最后一段之后的尾表须经内核确认为空。每批单独 `decide +kernel`，关闭异步 elaboration。保留所有原 `filters`、`pairs`、门表、费用、`optimal`、`witness`。
3. 核对 `workspace` 与 `replay`、活动文件的字节一致性，另将分批部分替回旧判定，要求复原原文件。原轮 `build.exit` 缺失继续按中断处理，后续只接受新轮次的完整构建与联合公理检查。若硬限、超时或检查失败，停止该轮并记录。
