# Portable Windows test dependency

The unmodified CPython 3.12.10 Windows x86-64 embeddable distribution is
from https://www.python.org/ftp/python/3.12.10/python-3.12.10-embed-amd64.zip
(download made for the release build). SHA-256:
4acbed6dd1c744b0376e3b1cf57ce906f9dc9e95e68824584c8099a63025a3c3

This is a runtime dependency, not Lean output or a build cache. It is
checked and unpacked fresh by verify.ps1, without installing anything
system-wide or changing Python/Lean in neighboring projects. Its own
license is in ../licenses/PYTHON-PSF.txt.
