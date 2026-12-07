# BUILD-RESULTS / 构建验收

Revision: 2026-12-07. Author: **thriller1982**. Public release v1.0.0; the reported builds were run before publication.

- Lean sources: 95/95 byte-for-byte identical to the preceding verified ZIP
  (original archive SHA256 bb517e08212a787c38c72a905d2b4aa6804f64b394cd89613d46a7322c9131d3); see LEAN-BASELINE-SHA256.txt.
- Fresh Linux build: PASS, official Lean 4.14.0 (commit 410fab728470),
  only Init plus project modules, -j1 -M768 --trust=0; 95 clean module
  builds, 584.7 s summed module time,
  493,372 KiB peak process RSS.
  131 #print axioms entries checked; only propext, Classical.choice and
  Quot.sound allowed. No forbidden declarations. All ten independent
  test suites passed (including deliberate failure controls).
- PDF: Tectonic 0.17.0 and Poppler; both papers regenerated and visually
  inspected at 112 dpi, 10/10 English and 10/10 Chinese pages.
  No clipped, overlapping, missing or unreadable text observed.
  Metadata and title pages match thriller1982; CC BY 4.0.
- Logs: logs/clean-verify.txt, logs/build-papers.txt and logs/pdf-layout.txt.

## Native Windows acceptance

Windows local verification: Microsoft Windows NT 10.0.26200.0; PowerShell 7.6.8; started UTC 2026-12-07T02:19:28.3651351Z
- Completed UTC 2026-12-07T02:38:11.3216310Z; exit code 0; wall time 1122.920 s; summed module time 1036.673 s; maximum observed Lean working-set peak 441660 KiB.
- The project used the existing parent Enter-Lean.ps1, Lean 4.14.0 (410fab728470), Init only, --trust=0, and the bundled offline Python 3.12.10. All 95 modules, 131 axiom checks and 10 independent suites passed.
- Verified all 95 source SHA256 values against the previous release; proof sources are unchanged.
- Raw log: logs/windows-clean-verify.txt.
- Temporary verifier output removed; no precompiled Lean objects, Lake folder, or TeX build cache retained.
