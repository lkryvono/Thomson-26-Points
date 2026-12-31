# Certificates

The computational part of the proof consists of statements that Lean's kernel proves by evaluating a checker on stored
data. The checkers and the theorems that derive a mathematical statement from an accepted check are in
[LeanCode](../LeanCode). The data are 67,023 further modules of the library `T26` and 61,472 files with
natural numbers, which these modules read. With 48 GB they are too large for the repository. They are stored in
20 compressed archives with 11.3 GB together, the files of the release `certificates` of this repository.
This folder holds the SHA-256 of all archives and the program that fetches, checks and unpacks them.

| Part | Contents | Modules | Number files | Archives | MB | Main theorems |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| `Stars` | The two certificates for the classes with at most one vertex of degree eight: lower bounds for the energy terms at the stars, for all pairs of neighbouring faces at a vertex. With them follow the prices of the stars and the exclusion of all but 72 of these classes | 22,015 | 17,019 | 4 | 1,778 | `Collected.negative`, `X3.Certificates.counts` |
| `Faces` | Three tables of lower bounds for the energy terms of a face, checked for all side lengths in 14 × 14 × 14 boxes | 2,472 | 749 | 3 | 330 | `X3.facesPaid`, `X3.labelB`, `X3.labelC` |
| `Search` | The search through the triangulations: the states of the search (`Scan26`), and the comparison of the prices that it uses with the prices of the certificates (`GAllBills`, `GAccount`, `FastInvoice`, `Free`) | 29,321 | 17,287 | 4 | 2,703 | `Collected.searched`, `X3.allFold`, `X3.allFoldL` |
| `Triangulations` | The triangulations at the end of the search: the labels and the mixtures of labels that exclude all but 1,267 of them (`Maps26`) | 403 | 0 | 1 | 13 | `Maps26.keys` |
| `Boxes` | The boxes of edge lengths for the last 1,267 triangulations (`Box`), the division of the ranges of the edges into boxes (`Hull`), and the tables of lower bounds for the function of a face that all boxes use (`G0` to `G4`) | 12,658 | 26,371 | 7 | 6,494 | `T26.Assembly.Production.settled8` |
| `Other` | The matrices and polynomials of the comparison with the configuration (`N26`), the data for adjacent vertices of degree four (`QuadK`), tables that several parts use, and the numbers that belong to modules of [LeanCode/T26](../LeanCode/T26) | 154 | 46 | 1 | 8 | `N26.net26`, `T26.test2_26` |

The words *star*, *class*, *price* and *box* are explained in
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). The sixth column gives the size
of the archives; the largest archive is `Boxes-03.tar.xz` with 1,195 MB.

## Modules and number files

The archives contain two kinds of files.

* Lean modules (`.lean`). They are the modules `T26.Certificates.<Family>.<Name>` of the library `T26`.
* Number files (all other files). Each of them belongs to one module, lies next to it, and has the name of the module.
  The module reads it with a command of [LeanCode/T26Reader.lean](../LeanCode/T26Reader.lean), for example
  `readBook16 "Box….bin"`. The command adds definitions whose values are the natural numbers of the file. They become
  part of the compiled module, and the kernel evaluates the checkers on them.

Nobody has to trust a number file: the kernel evaluates the checks on the numbers that were read, and a wrong number can only
make a check fail. Then the module does not compile. All
modules and number files were written by programs. The programs are not part of this repository, and the proof does not
depend on them.

Lake does not know that a module reads a number file. If you change a number file by hand, change its module too or
remove the compiled files, so that Lake compiles the module again.

## Unpacking

From the root of the repository:

```sh
python3 Certificates/unpack.py
```

The program looks for the archives in the folder `Certificates/archives`. It downloads those that are not there with the
GitHub command line program (`gh release download certificates`, after `gh auth login`). Without `gh`, download the files
of the release in a browser and put them into this folder. Before the program unpacks anything, it compares every archive
with [ARCHIVES.sha256](ARCHIVES.sha256), and it stops if one is missing or differs. It needs Python 3.8 or later with
xz support.

```sh
python3 Certificates/unpack.py --from DIR   # the archives lie in the folder DIR
python3 Certificates/unpack.py --check      # compare every unpacked file with the archives, byte for byte
python3 Certificates/unpack.py --clean      # remove the unpacked files again
```

On Linux the archives can also be checked with `sha256sum -c ../ARCHIVES.sha256` in the folder `Certificates/archives`.
The file [.gitignore](../.gitignore) keeps the unpacked files out of the repository. After the unpacking and the check the
archives are not needed any more.
