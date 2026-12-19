# 第二次完整分段检查

2026-12-18 23:31 UTC。三份[小样本](batches-protocol.md)正常，三份[修订后的缺段对照](omit-revision.md)均在缺段连接处得到类型错误。第一次完整检查第一个模块 `BorrowedProfile12` 在连接三轮时[引用了不存在的 `Bool.and_eq_true.mpr`](batches-01/full-BorrowedProfile12/stdout)，退出 1，后两份没有执行。保留记录。将生成器中的两处引用改为工具链 `Init/Data/Bool.lean` 第 176 行的 `Bool.and_eq_true_iff.mpr`。检查三份小样本和缺段对照的内容与此前相同，不重做它们。对完整表按原预算和次序另开 `batches-02`，检查新输出，并从单独解包根再生成证书比较原始字节。资源或证明失败时仍就地停止。
