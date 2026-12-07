# 边极大三均匀超树的最少边数 / Minimum size of edge-maximal 3-uniform hypertrees

**主结论。** 在 Katona–Szabó 的定义下，n 个顶点的边极大三均匀超树的最少
边数为 n²/8 + o(n²)，而原猜想的 n²/4 − O(n) 下界不成立。有限下界为
**40m + 15n ≥ 5n²**，且对每个充分大的阶都有匹配首项的构造，上界误差为 O(n^(3/2))。另证近极值例可近乎等分，且跨部超边只占低阶数量。

本版本公开供复核，未经同行评审。文献检索未发现此前解答，但不构成绝对全球首发、优先权或最终新颖性的证明。

## 作者、许可与文献版本 / Author, licenses and version mapping

署名 / Author: **thriller1982**。

本 `palomar` 分支提交快照中的第一方源码、原创文档、手稿（TeX）及 PDF 均按根目录 [MIT 许可](LICENSE) 发布。历史 `v1.0.0` 与 Zenodo 归档沿用各自的发布许可说明。

### 第三方材料 / Third-party material

- `runtime/python-3.12.10-embed-amd64.zip` 是未经修改的 CPython 3.12.10 Windows x64 嵌入式发行包。CPython 适用 Python Software Foundation License，发行包内组件各自适用随包提供的条款。
- `licenses/PYTHON-PSF.txt` 是随附的 Python 上游许可及归属声明，记录 PSF、早期 Python 及相关第三方组件的条款。
- `paper/paper-en.pdf` 和 `paper/paper-zh.pdf` 中嵌入的 Latin Modern 字体子集适用 [GUST Font License](https://ctan.org/pkg/lm)，Computer Modern 和 AMS Fonts 子集适用 [SIL Open Font License 1.1](https://ctan.org/tex-archive/fonts/amsfonts)。`paper/paper-zh.pdf` 中嵌入的 Noto Serif CJK 字体子集适用 [SIL Open Font License 1.1](https://github.com/notofonts/noto-cjk/blob/main/Serif/LICENSE)。

- [Discrete Mathematics (2016) 正式版](https://doi.org/10.1016/j.disc.2016.01.004)：Conjecture 10。
- [Szabó, DMGT (2016) 正式版](https://doi.org/10.7151/dmgt.1855)：同一命题为 Conjecture 21；
  Theorems 20、22 分别是偶数阶构造和下界。
- [Szabó, arXiv v5](https://arxiv.org/abs/1406.2714v5)：相应编号为 Conjecture 9、Theorems 12、13。
- [Szabó 2022 Corrigendum](https://doi.org/10.7151/dmgt.2253)：只修正 DMGT Theorem 10
  的证明（链长至多两条边的 2-hypertree 的上界），不涉及本猜想或上述上下界。

## 引用 / Citation

thriller1982 (2026). *The minimum size of edge-maximal 3-uniform hypertrees*, v1.0.0.
[GitHub Release v1.0.0](https://github.com/thriller1982/edge-maximal-hypertree/releases/tag/v1.0.0).
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24912949.svg)](https://doi.org/10.5281/zenodo.24912949) [Zenodo version DOI: 10.5281/zenodo.24912949](https://doi.org/10.5281/zenodo.24912949).

## 从哪里读 / Entry points

- paper/paper-zh.pdf、paper/paper-en.pdf：完整中英文手证，附 LaTeX 源文件。
- Lean/SharpAsymptotic.lean：sharp_asymptotic 对实际取到的最小值作有理夹逼，
  conjecture10_false 按原猜想的有限式给出反例。
- Lean/ClippedMain.lean：最强的有限半圈饱和下界；Lean/UpperMain.lean：构造、边数和全阶数参数；
  Lean/DiagonalUpper.lean：共享格点与最强上界的整数平方证书；
  Lean/SphereUpper.lean：独立的球层端口构造。
- Lean/EdgeStability.lean：近均衡划分、完整影子和跨部超边的定量稳定性。
- Lean/Audit.lean、Lean/UpperAudit.lean：入审声明。
- REVIEW.md：定义对齐、文献核对、对抗测试与证明边界；logs/：复跑和排版日志。

## 从零核验 / Replay

本分支的 lean-toolchain 固定为 Lean **4.35.0-rc2**。复现需要该版本 和 Python 3（仅标准库），无需 Mathlib 或外部证明器。

Linux：

    sha256sum -c SHA256SUMS.txt
    LEAN_BIN=/absolute/path/to/lean ./verify.sh

脚本从空编译目录开始，用 -j1 -M768 --trust=0 逐模块构建，报告耗时和峰值内存，
审计公理并运行独立检查。ZIP 不含预编译 .olean。

Windows：在 PowerShell 7 从项目根目录运行：

    .\verify.ps1 -Clean

默认使用项目随附的离线 Windows x64 Python 运行时，只在独立临时目录解包，
退出时清理。亦可用 -PythonExe 指向现有 Python 3.11+ 可执行文件。
BUILD-RESULTS.md 和 logs/ 记录 v1.0.0 发布版的原始验收。

Palomar 通过 comparator.json 比对 Challenge.lean 中的五条主声明和
Solution.lean 导出的完整证明。Challenge 开头的定义与 Lean/StatementModel.lean 一致。

排版复现：安装 Tectonic（本次使用 0.17.0）、Noto Serif/Sans CJK SC 字体与
Poppler，运行 ./build-papers.sh。PDF 和逐页 PNG 输出到 .paper-build。
首次构建若缺少 TeX 缓存，Tectonic 需要获取公开 TeX 资源。

## How to cite

**thriller1982** ([ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X)). Cite the archived version via [DOI 10.5281/zenodo.24912949](https://doi.org/10.5281/zenodo.24912949) or use [CITATION.cff](CITATION.cff).
