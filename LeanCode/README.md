# LeanCode

The Lean code of the verification: the checkers with their soundness theorems, the analytic part of the
proof, and the assembly. The folder is the source directory of two Lake libraries; the module
`T26.N26.Net` is the file `T26/N26/Net.lean`.

| Path | Contents |
| --- | --- |
| [T26](T26) | The proof of the theorem for 26 points: 1,679 modules with 143,701 lines, written to be read. 1,251 of them lie directly in this folder and the others in the subfolders `Ball`, `CAP`, `Core`, `Join26`, `Maps26`, `N26`, `Net`, `Pilot`, `R5`, `R6`, `Scan26`, `Signed26` and `Twin`. The table below sorts them by topic. |
| `T26/Certificates` | The data modules of the certificates. They belong to the same library, but they are not stored in this folder: `Certificates/unpack.py` writes them there from the archives of the release. See [Certificates/README.md](../Certificates/README.md). |
| [T26Reader.lean](T26Reader.lean) | The reader of the number files of the certificates. It only produces definitions and theorems for the kernel, which checks each of them. Lake compiles this module to native code (`precompileModules`), because it reads large files; it is not a part of the argument. |
| [T26Reader/Slim.lean](T26Reader/Slim.lean) | Two further commands of the reader, for number files that hold their data in a shorter form. They expand the data, and the kernel sees only the expanded numbers. |

The proof ends in [Showcase_WithProofs.lean](../Showcase_WithProofs.lean), which derives the theorem
`Thomson26Points.thomson_26_points` from `T26.thomson26` in
[T26/Join26/Final.lean](T26/Join26/Final.lean).

A checker is a function with values in `Bool` that computes with natural numbers and integers. A
certificate is accepted by a theorem `check data = true := by decide +kernel`, which the Lean kernel
proves by evaluating the checker; the soundness theorem of the checker turns this into a statement
on real numbers. No file uses `native_decide`, `sorry` or an additional axiom.

## The modules of T26

The sections are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf); its Table 7
gives the theorem and the file for each statement of the text. The names of the modules are not
systematic. The table therefore names for each topic the modules to begin with, and the list at the end
of this page contains all modules of each topic. Theorem names are given without the prefix `T26` of
their namespace, except for names in the namespaces `Buckets`, `Cert`, `Collected`, `G16`, `Maps26`,
`N26`, `Net`, `Signed26`, `Thomson26` and `X3`, which have no such prefix.

| Topic | Modules | Lines | Contents, and where to begin |
| --- | ---: | ---: | --- |
| 1. Model, statement, minimizers | 12 | 789 | Sections 1 to 3 and 13. Configurations and the energy ([Model](T26/Model.lean)), the statement of the theorem (`Thomson26.Statement`, [Signed26.Showcase](T26/Signed26/Showcase.lean)), existence of a minimizer (`exists_minimizer`, [Minimizer](T26/Minimizer.lean)), the equations of equilibrium (`stationary_of_minimizes`, [Stationary](T26/Stationary.lean)), and the end of the proof ([Conclusion](T26/Conclusion.lean); `Join26.thomson26_parts`, [Join26.Parts](T26/Join26/Parts.lean); `thomson26`, [Join26.Final](T26/Join26/Final.lean)). |
| 2. General arithmetic | 11 | 2,152 | Section 2.4. Packed natural numbers, interval arithmetic and positive semidefinite matrices ([CAP.Core.Packed](T26/CAP/Core/Packed.lean), [CAP.Interval.Kernel](T26/CAP/Interval/Kernel.lean), [Ball.MatrixSound](T26/Ball/MatrixSound.lean)). |
| 4. The configuration | 17 | 1,408 | Section 4. The twenty-five numbers and the solution of the equations of equilibrium near them (`Signed26.Orbit.exists_unique_reference`, [Signed26.OrbitRoot](T26/Signed26/OrbitRoot.lean)), its energy and inner products (`Signed26.Orbit.energy_bounds`, `Signed26.Orbit.gram_close`, [Signed26.OrbitValues](T26/Signed26/OrbitValues.lean)). The rational data are in [Signed26.OrbitData](T26/Signed26/OrbitData.lean). |
| 5a. Comparison near the configuration | 28 | 4,496 | Sections 5.1 to 5.4. The nearest copy of the configuration (`Net.exists_nearest`, [Net.Nearest](T26/Net/Nearest.lean)), the identity for the energies (`Net.force_identity_dot`, [Net.Force](T26/Net/Force.lean)), the sum of the inequalities ([Net.Main](T26/Net/Main.lean)), and the form for a box (`Ball.Cert.Packed.hasNet`, [NetJoin](T26/NetJoin.lean)). |
| 5b. Certificate of the comparison | 46 | 4,366 | Sections 5.4 and 5.5. The six pieces for the three centres (modules `N26.X…`, `N26.S1…`, `N26.S2…`) and the comparison (`N26.net26`, [N26.Net](T26/N26/Net.lean)). The modules `R5.…` contain the tables of the polynomials and the test for the inner products (`Ball.Cert.Packed.exterior`, [R5.Packed](T26/R5/Packed.lean)). |
| 6a. Harmonic bounds | 5 | 513 | Section 6.1. Legendre polynomials, the addition theorem for spherical harmonics, and lower bounds for sums over all pairs of points (`series_pairs`, `zonal_marks`, [Harmonic](T26/Harmonic.lean)). |
| 6b. Distances | 157 | 14,340 | Sections 6.2 to 6.4. Bounds with marked points: the least distance (`Two.separation26`, [Separation26](T26/Separation26.lean)), the ball in the convex hull (`Two.support26`, [Support26](T26/Support26.lean)), long edges (`Two.longest26`, [Longest26](T26/Longest26.lean); `Two.side16_26`, [Side26](T26/Side26.lean)), and short pairs (`Two.exposure26`, [Exposure26](T26/Exposure26.lean)). The data are in the modules of this topic. |
| 7. The triangulation of the convex hull | 85 | 7,613 | Section 7. The convex hull as a triangulation of the sphere (`CaseGeometry.boundary_facets`, [HullFacetSets](T26/HullFacetSets.lean)), no vertex of degree three (`noThree26`, [NoThree26](T26/NoThree26.lean)), three-cycles are faces (`CaseGeometry.Faceted.facial`, [Facial](T26/Facial.lean)), two adjacent faces (`turn_sign`, [FanEdge](T26/FanEdge.lean); `eligible_unique`, [Crossing](T26/Crossing.lean)), common neighbours (`common_of_min`, [R6.Pair26](T26/R6/Pair26.lean)), and the summary [Geometry26](T26/Geometry26.lean). |
| 8a. Energy bound for a fixed triangulation | 11 | 1,286 | Sections 8.1 and 8.2. The inequality (`Face.Price.hull_bound`, [HullEnergy](T26/HullEnergy.lean)) and the bound for the function of one face on a cell (`Face.Branch.cell_lower`, [CellLower](T26/CellLower.lean)). |
| 8b. Adjacent vertices of degree four | 44 | 2,320 | Section 8.3. The checker for the two adjacent stars and the bound (`Quad.sufficient`, [QuadConclude](T26/QuadConclude.lean); `test2_26`, [Test2](T26/Test2.lean)). |
| 9a. Large degrees | 106 | 4,754 | Section 9.2. Degrees at most eight (`degree26`, [R6.P11](T26/R6/P11.lean)) and at most two vertices of degree eight (`eights26`, [R6.P12](T26/R6/P12.lean)). The certificates are described in [R6.Degrees](T26/R6/Degrees.lean); the modules with a final `N` or `T`, with or without a digit, contain the parts of the two certificates. |
| 9b. The classes and their prices | 26 | 2,461 | Section 9.3. The numbers of vertices of each degree (`Census.complete`, [Count15](T26/Count15.lean)), the lists of the classes (`Buckets.outside`, [Buckets](T26/Buckets.lean)), the classes without a triangulation (`X3.impossible`, [GSeats](T26/GSeats.lean)), the corrections for the classes ([Flow26](T26/Flow26.lean), [Contracts26](T26/Contracts26.lean)), and the sum of the prices over the vertices ([Settlement](T26/Settlement.lean); `X3.Certificates.counts`, [AllX3](T26/AllX3.lean)). |
| 9c. Words around a vertex | 36 | 2,633 | Sections 9.1 and 9.3. The checker for the sum of the corner numbers at a vertex, for all words and all lengths of the edges at the vertex ([Finish13](T26/Finish13.lean), [Path13](T26/Path13.lean)). |
| 9d. Certificates of the classes | 121 | 8,302 | Section 9.3. The two certificates, for $n_8=0$ (names with `260`) and for $n_8\le1$ (names with `261`): the energy bound with colours ([G2Hue](T26/G2Hue.lean), [G2Charges](T26/G2Charges.lean), [G2Survey](T26/G2Survey.lean)), the tables for all pairs of adjacent faces at a vertex ([Track260](T26/Track260.lean), [Sectors260](T26/Sectors260.lean)), and the comparison of the stored prices with them ([G2Pricing](T26/G2Pricing.lean), [G2Receipts](T26/G2Receipts.lean)). |
| 10a. The checker for the function of a face | 127 | 10,631 | Sections 8.2, 9.1 and 10.2. Lower bounds for the function of a face for all lengths of its sides, with interval arithmetic for many cells at once ([Alg16](T26/Alg16.lean), [Interval16](T26/Interval16.lean), [Combine16](T26/Combine16.lean), [Trial16](T26/Trial16.lean)). The tables of the search, of the labels and of the classes use it. |
| 10b. The tables of the faces | 30 | 3,070 | Sections 10.2 and 11. The values of the faces for the search (`G16.ProdA.whole`, [Tariff26A](T26/Tariff26A.lean); `X3.facesPaid`, [FacesPaid](T26/FacesPaid.lean)) and the two tables for the labels (`X3.labelB`, [Label26B](T26/Label26B.lean); `X3.labelC`, [Label26C](T26/Label26C.lean)). |
| 10c. Partial triangulations and the steps of the search | 35 | 2,830 | Section 10. The state of the search as natural numbers, the reasons to stop, and the first soundness theorem ([Core.Model](T26/Core/Model.lean), [Discharge](T26/Discharge.lean)). |
| 10d. Many branches at once | 101 | 8,758 | Section 10.4. The program that treats many partial triangulations with one operation, with the tables of faces and stars, and the proof that it agrees with the steps of the search ([Candidates](T26/Candidates.lean), [CapacityAll](T26/CapacityAll.lean), [StarNet](T26/StarNet.lean), [Route](T26/Route.lean)). This copy of the program is for triangulations with at most one vertex of degree eight. |
| 10e. Holes, first star and mirror image | 26 | 2,934 | Sections 10.1 and 10.3. The third vertex at a hole (`Search.Surface.same_hole`, [GeoTopo](T26/GeoTopo.lean)), the choice of the first vertex (`Search.Surface.pickSeed`, [GeoSelect](T26/GeoSelect.lean)), and the starting words (`Search.Surface.rootCoverage`, [GeoRoot](T26/GeoRoot.lean)). |
| 10f. Search with prices of the stars | 39 | 4,846 | Section 10.2. The program that also counts the prices of the words, and its connection with the certificates of the classes ([OptEnd](T26/OptEnd.lean)). The modules `Single…` and `Double…` contain this connection for the two copies of the program ([SingleContract](T26/SingleContract.lean), [SingleNeed](T26/SingleNeed.lean)). |
| 10g. The results of the search | 21 | 2,074 | Section 10.4. The pieces of the search are joined for each class ([Scan26.SingleLaw](T26/Scan26/SingleLaw.lean), [Scan26.DoubleLaw](T26/Scan26/DoubleLaw.lean), [Scan26.Roots](T26/Scan26/Roots.lean)) and for all classes (`Collected.searched`, [G2Collected](T26/G2Collected.lean); `X3.allFold`, `X3.allFoldL`, [FoldClasses26](T26/FoldClasses26.lean)). |
| 10h. The copy of the search for two vertices of degree eight | 166 | 16,307 | Section 10.4. The folder `Twin` contains a second copy of the program and of its soundness theorems. It allows two vertices of degree eight ([Twin.Entry](T26/Twin/Entry.lean), [Twin.Free](T26/Twin/Free.lean)). |
| 11. Single triangulations | 33 | 2,394 | Section 11. The bounds with one label and with mixtures of labels for each vertex (`Labels.Plain.quick_deletes`, [QuickProof](T26/QuickProof.lean); `Labels.Mix.deletes`, [MixedProof](T26/MixedProof.lean)), and the triangulations that remain (`Maps26.sound`, [Maps26.Core](T26/Maps26/Core.lean); `Maps26.keys`, [Maps26.Keys](T26/Maps26/Keys.lean)). |
| 12a. Boxes: the inequality and the arithmetic | 260 | 18,128 | Section 12. The data of a box (`Cert.Data`, [Check](T26/Check.lean)) and their connection with the chords ([BillFields](T26/BillFields.lean)), and the bounds at the edges and at the pairs that are not edges, for many of them at once ([ColumnEnd](T26/ColumnEnd.lean), [FixInvoice](T26/FixInvoice.lean), [DensePaid](T26/DensePaid.lean)). |
| 12b. Boxes: the function of a face on a grid | 113 | 12,722 | Section 12.2. Lower bounds of the angles and of the function of a face at the nodes of a grid, the step from the nodes to all lengths in a box ([NodeLower9](T26/NodeLower9.lean), [Swift](T26/Swift.lean)), and the lower bound for the energy in the box (`Node.lowerSum9`, [FaceSum9](T26/FaceSum9.lean)). The modules [Lazy](T26/Lazy.lean) and [LazyEq](T26/LazyEq.lean) contain the same functions in a form that the kernel evaluates faster, with the proof that they are equal. |
| 12c. Assembly of the boxes and of the proof | 23 | 1,574 | Sections 12.2 and 13. The bound for one box is turned into the statement on congruence (`Assembly.Production.pay9`, [BoxPay](T26/BoxPay.lean)), the division of the ranges of the edges into boxes ([BoxShelf](T26/BoxShelf.lean), [BoxImage](T26/BoxImage.lean)), the list of the triangulations with their boxes ([BoxWhole](T26/BoxWhole.lean)), and the parts of the theorem as named statements ([R6.Assembly](T26/R6/Assembly.lean), [R6.Ledger](T26/R6/Ledger.lean)). |

## Parts of the certificates

The archives of the release have six parts. The modules that contain their checkers are in the
following topics.

| Part | Contents | Topics |
| --- | --- | --- |
| Stars | the two certificates for the classes, that is the tables of the faces and the words around a vertex, and the prices | 9b, 9c, 9d |
| Faces | the three tables for the values of a face | 10a, 10b |
| Search | the searches through the partial triangulations | 10c to 10h |
| Triangulations | the bounds for the triangulations that the search leaves, and the lists of the last 1,267 | 11 |
| Boxes | the 8,384 certificates for boxes, and the tables of lower bounds for the function of a face that all boxes use | 12a, 12b, 12c |
| Other | the comparison near the configuration, the adjacent vertices of degree four, the vertices of large degree, and the remaining small certificates | 4, 5b, 8b, 9a |

## Names in the comments

| Name | Meaning |
| --- | --- |
| `P1` to `P30`, `A02`, `A04`, `A10`, `C01`, `C06` | Numbers of the statements and certificates in an earlier plan of the proof. They are not used in the text. |
| hull, `Faceted` | A triangulation of the sphere whose vertices are the points of a minimizer; the text calls it a hull triangulation (Section 7.1). |
| dart, tile, star, rim, spoke | A dart is an edge with a direction, a tile is a face, the star of a vertex consists of the faces at this vertex, the rim is the cycle of its neighbours, and the spokes are the edges from the vertex to them. |
| colour, hue, word | The colour of a vertex is a number that depends on its degree, and a word is the cyclic sequence of the colours of the neighbours (Section 9.1). |
| fee, price, bill, charge, debit, credit, toll | Amounts of energy that a face, a vertex or an edge contributes to a sum. Transfers have opposite signs at the two places that they connect. |
| contract, card | The statement of one certificate for a class: which words cost how much, and the budget of the class (Section 9.3). |
| lane | A part of a natural number with a fixed number of binary digits. One operation on the whole number acts on all lanes at once. |
| book, page, bank, tape, roster | Lists of stored data, usually packed in a few natural numbers. |
| guard | A bound that shows that the point under consideration is outside the region of the comparison in Section 5. |
| net, centre | The three explicit configurations of Section 5, and the balls around their matrices of inner products. |
| `T28`, `Lean4CAP` | Two other projects from which some lemmas were adapted. |

## All modules by topic

<details>
<summary>1. Model, statement, minimizers (12 modules)</summary>

`Conclusion`, `Join26.End`, `Join26.Final`, `Join26.Parts`, `Minimizer`, `Model`, `Order`, `OrderCheck`, `Reduce26`, `Showcase26`, `Signed26.Showcase`, `Stationary`

</details>

<details>
<summary>2. General arithmetic (11 modules)</summary>

`Ball.Dominant`, `Ball.Hex`, `Ball.Kernel`, `Ball.MatrixSound`, `Ball.Triangular`, `CAP.Core.Packed`, `CAP.Core.PackedLemmas`, `CAP.Interval.Ball`, `CAP.Interval.Kernel`, `R5.Force`, `SignedBase`

</details>

<details>
<summary>4. The configuration (17 modules)</summary>

`OrbitValues`, `Signed26.NetReady`, `Signed26.OrbitBounds`, `Signed26.OrbitBox`, `Signed26.OrbitCheck`, `Signed26.OrbitData`, `Signed26.OrbitDeriv`, `Signed26.OrbitEnclose`, `Signed26.OrbitFrame`, `Signed26.OrbitJoin`, `Signed26.OrbitKernel`, `Signed26.OrbitLip`, `Signed26.OrbitNet`, `Signed26.OrbitReal`, `Signed26.OrbitRoot`, `Signed26.OrbitSymmetry`, `Signed26.OrbitValues`

</details>

<details>
<summary>5a. Comparison near the configuration (28 modules)</summary>

`Ball.Align`, `Ball.Align0`, `Ball.Bern`, `Ball.Bits`, `Ball.Curve`, `Ball.Data`, `Ball.Duel`, `Ball.Endpoint`, `Ball.Force`, `Ball.Guard`, `Ball.Halves`, `Ball.Slot`, `Ball.Sound`, `Net.Basic`, `Net.Cut`, `Net.Force`, `Net.Geo`, `Net.Join`, `Net.K`, `Net.KC`, `Net.Main`, `Net.Nearest`, `Net.Pos`, `Net.S`, `Net.Sum`, `Net.Table`, `NetGrams`, `NetJoin`

</details>

<details>
<summary>5b. Certificate of the comparison (46 modules)</summary>

`N26.Frame`, `N26.Gram`, `N26.Net`, `N26.Points`, `N26.S1`, `N26.S1B`, `N26.S1BEnd`, `N26.S1BGeo`, `N26.S1BPsd`, `N26.S1End`, `N26.S1Geo`, `N26.S1Psd`, `N26.S2`, `N26.S2B`, `N26.S2BEnd`, `N26.S2BGeo`, `N26.S2BPsd`, `N26.S2End`, `N26.S2Geo`, `N26.S2Psd`, `N26.X`, `N26.XB`, `N26.XBEnd`, `N26.XBGeo`, `N26.XBPsd`, `N26.XEnd`, `N26.XGeo`, `N26.XPsd`, `R5.B`, `R5.C`, `R5.D`, `R5.G`, `R5.K`, `R5.Meta`, `R5.P1`, `R5.P2`, `R5.P3`, `R5.P4`, `R5.Packed`, `R5.Poly`, `R5.R`, `R5.Range`, `R5.S`, `R5.Slot`, `R5.SlotK`, `R5.SlotS`

</details>

<details>
<summary>6a. Harmonic bounds (5 modules)</summary>

`Harmonic`, `ZonalAddition`, `ZonalFeatures`, `ZonalLegendre`, `ZonalRotation`

</details>

<details>
<summary>6b. Distances (157 modules)</summary>

`Bounds`, `CapBase`, `Exposure26`, `ExposureBasic`, `ExposureCase0`, `ExposureCase1`, `ExposureCase10`, `ExposureCase11`, `ExposureCase12`, `ExposureCase13`, `ExposureCase14`, `ExposureCase15`, `ExposureCase16`, `ExposureCase17`, `ExposureCase18`, `ExposureCase19`, `ExposureCase2`, `ExposureCase20`, `ExposureCase21`, `ExposureCase22`, `ExposureCase23`, `ExposureCase24`, `ExposureCase3`, `ExposureCase4`, `ExposureCase5`, `ExposureCase6`, `ExposureCase7`, `ExposureCase8`, `ExposureCase9`, `ExposureData`, `LeastSpread`, `LongNormal`, `LongPair`, `LongSide`, `LongSound`, `LongStep`, `Longest26`, `PlaneA0`, `PlaneA1`, `PlaneA10`, `PlaneA11`, `PlaneA12`, `PlaneA2`, `PlaneA3`, `PlaneA4`, `PlaneA5`, `PlaneA6`, `PlaneA7`, `PlaneA8`, `PlaneA9`, `PlaneC0`, `PlaneC1`, `PlaneC2`, `PlaneC3`, `PlaneC4`, `PlaneC5`, `PlaneC6`, `PlaneC7`, `PlaneL0`, `PlaneL1`, `PlaneL10`, `PlaneL11`, `PlaneL12`, `PlaneL2`, `PlaneL3`, `PlaneL4`, `PlaneL5`, `PlaneL6`, `PlaneL7`, `PlaneL8`, `PlaneL9`, `R6.Dis`, `R6.Dis5710`, `R6.Dis5730`, `R6.Dis5742`, `R6.Dis5753`, `R6.Dis5761`, `R6.Dis5767`, `R6.Dis5771`, `R6.Dis5774`, `R6.Dis5775`, `R6.Disjoint`, `R6.Gain`, `Sep520`, `Sep548`, `Sep561`, `Sep566`, `Sep568`, `Sep569`, `SepBase`, `SepStep`, `Separation26`, `SeriesA`, `SeriesC`, `SeriesL`, `Side26`, `SpreadPlane`, `StepsA`, `StepsC`, `StepsL`, `Support26`, `TriCert`, `TriData26`, `TwoBound`, `TwoBoxes`, `TwoCap`, `TwoCells`, `TwoChecks`, `TwoExpose`, `TwoExposure`, `TwoFeature`, `TwoFour`, `TwoFourBase`, `TwoFourCell`, `TwoFourEnergy`, `TwoFourFree`, `TwoFourPair`, `TwoGram`, `TwoGramTable`, `TwoHeight`, `TwoLane`, `TwoLegendre`, `TwoLegendreTable`, `TwoLift`, `TwoMarkShift`, `TwoMarks`, `TwoNode`, `TwoNormal`, `TwoPack`, `TwoPackSound`, `TwoPair`, `TwoPairMain`, `TwoPairReal`, `TwoPairRel`, `TwoPairScal`, `TwoPlane`, `TwoPoly`, `TwoPolySound`, `TwoRad4`, `TwoRadial`, `TwoRadialTable`, `TwoShift`, `TwoShiftPoly`, `TwoSide`, `TwoSideSound`, `TwoStep`, `TwoStrip`, `TwoStripSound`, `TwoSupport`, `TwoTab`, `TwoTabSound`, `TwoTable`, `TwoTableMain`, `TwoTableSound`, `TwoThree`, `TwoTri`, `TwoTriSound`

</details>

<details>
<summary>7. The triangulation of the convex hull (85 modules)</summary>

`Corners`, `Crossing`, `DiskCone`, `DiskCount`, `DiskFlow`, `DiskMetric`, `DiskPlane`, `Eligible`, `Facial`, `FanEdge`, `FanPlane`, `FanUnique`, `FourLink`, `FourPatch`, `FourRim`, `FourRing`, `Geometry26`, `GeometryHullInterior`, `GlobalAtlas`, `GlobalContract`, `GlobalDarts`, `GlobalHull`, `HullBoundarySimplex`, `HullBoundaryTiles`, `HullCircleCoordinates`, `HullCircularGaps`, `HullCircularOrder`, `HullCliqueBasis`, `HullCliqueTile`, `HullCounts`, `HullDartEncoding`, `HullDartMap`, `HullEdgeIncidence`, `HullEdgeNeighborhood`, `HullEdgesDisjoint`, `HullEulerColors`, `HullEulerInequality`, `HullEulerPhysical`, `HullEulerSectors`, `HullFaceSupport`, `HullFacetIntersections`, `HullFacetPivot`, `HullFacetSets`, `HullFanCoordinates`, `HullFanCover`, `HullFanOverlap`, `HullLinkCycle`, `HullLinkSuccessor`, `HullLowerDegree`, `HullMask`, `HullMeshConnected`, `HullNeighborAzimuth`, `HullNeighborhoodCycle`, `HullOrientedSides`, `HullPhysicalAngles`, `HullPlanarFan`, `HullPolygonTiles`, `HullRadialProjection`, `HullSecondTriangle`, `HullShortestSector`, `HullSignedAtlas`, `HullSupportingCells`, `HullTangentFrame`, `HullTangentSectors`, `HullTileCones`, `HullTileIntersections`, `HullTriangularShell`, `Mask`, `Match26`, `NoThree26`, `PhysicalFace`, `PhysicalOrientation`, `PhysicalPairedFace`, `R6.Angles`, `R6.Cap`, `R6.Expose`, `R6.Frame`, `R6.Pair26`, `Star`, `TileCount`, `TileSum`, `TriAngles`, `TriEnergy`, `TriJoin`, `TriStar`

</details>

<details>
<summary>8a. Energy bound for a fixed triangulation (11 modules)</summary>

`CellLower`, `Charge`, `ChargeSum`, `ChordCurvature`, `ChordJet`, `FaceAngle`, `FaceCell`, `FaceCos`, `HullEnergy`, `P16Real`, `PriceForm`

</details>

<details>
<summary>8b. Adjacent vertices of degree four (44 modules)</summary>

`ColourBound`, `QuadAngle`, `QuadAxes0`, `QuadAxes1`, `QuadAxes10`, `QuadAxes11`, `QuadAxes2`, `QuadAxes3`, `QuadAxes4`, `QuadAxes5`, `QuadAxes6`, `QuadAxes7`, `QuadAxes8`, `QuadAxes9`, `QuadBands`, `QuadBox`, `QuadBoxSound`, `QuadCalc`, `QuadCheck`, `QuadConclude`, `QuadCut`, `QuadData`, `QuadDone`, `QuadFamily0`, `QuadFamily1`, `QuadFamily2`, `QuadFamily3`, `QuadGeom`, `QuadGrad`, `QuadLocal`, `QuadMv`, `QuadOutside`, `QuadParts`, `QuadPatchCost`, `QuadPlane`, `QuadRadial`, `QuadRows`, `QuadTest`, `QuadTotal`, `QuadTree`, `Test2`, `TwoColour`, `WideData`, `WideRad`

</details>

<details>
<summary>9a. Large degrees (106 modules)</summary>

`R6.AnglesPack`, `R6.Blocks`, `R6.Checks`, `R6.Cost`, `R6.CoverN`, `R6.CoverN0`, `R6.CoverN1`, `R6.CoverT`, `R6.CoverT0`, `R6.CoverT1`, `R6.CoverT2`, `R6.CoverT3`, `R6.CoverT4`, `R6.Degrees`, `R6.Express`, `R6.FacesN`, `R6.FacesT`, `R6.Fan`, `R6.FastPoint`, `R6.Fence`, `R6.Fetch`, `R6.Fit`, `R6.Fold`, `R6.Forest`, `R6.Fraction`, `R6.GateN4`, `R6.GateN5`, `R6.GateN6`, `R6.GateT4`, `R6.GateT5`, `R6.GateT6`, `R6.GateT7`, `R6.GateT8`, `R6.Grid`, `R6.HarmN`, `R6.HarmT`, `R6.KGate`, `R6.KeysN`, `R6.KeysN0`, `R6.KeysT`, `R6.KeysT0`, `R6.KeysT1`, `R6.Knots`, `R6.Kron`, `R6.Lanes`, `R6.Leg35`, `R6.LimitT`, `R6.Market`, `R6.Maximum`, `R6.Order`, `R6.Outer`, `R6.OuterBound`, `R6.OuterN`, `R6.OuterT`, `R6.P11`, `R6.P12`, `R6.PassedN`, `R6.PassedT`, `R6.Patch`, `R6.PayN`, `R6.PayN0`, `R6.PayN1`, `R6.PayT`, `R6.PayT0`, `R6.PayT1`, `R6.PayT2`, `R6.PayT3`, `R6.Pieces`, `R6.PlanN`, `R6.PlanT`, `R6.PlaneN`, `R6.PlaneT`, `R6.Point`, `R6.PointsN`, `R6.PointsN0`, `R6.PointsN1`, `R6.PointsN2`, `R6.PointsT`, `R6.PointsT0`, `R6.PointsT1`, `R6.PointsT2`, `R6.PointsT3`, `R6.PointsT4`, `R6.PointsT5`, `R6.PointsT6`, `R6.PointsT7`, `R6.RadFee`, `R6.RailsN`, `R6.RailsN0`, `R6.RailsT`, `R6.RailsT0`, `R6.RailsT1`, `R6.Range`, `R6.Ready`, `R6.RingSum`, `R6.Scatter`, `R6.Slices`, `R6.Spans`, `R6.Stars`, `R6.Surface`, `R6.TreesN`, `R6.Vector`, `R6.VerifiedN`, `R6.VerifiedT`, `R6.Wheel`, `RateMono`

</details>

<details>
<summary>9b. The classes and their prices (26 modules)</summary>

`Actual26`, `AllX3`, `Assembled26`, `Buckets`, `Contracts26`, `Count15`, `Cyclic26`, `Finance`, `Floors26`, `Flow26`, `GSeats`, `JointP01Bill`, `JointP01Tariff`, `JointP2Bill`, `Market26`, `P2Bill`, `P2Tariff`, `Pass26`, `Policy26`, `R6.Classes`, `Redis14`, `Rotation26`, `Seat26`, `Settlement`, `Travel26`, `Warehouse26`

</details>

<details>
<summary>9c. Words around a vertex (36 modules)</summary>

`AltLower`, `Bill13`, `Blend13`, `Budget13`, `ChordSound`, `Cycle13`, `Finish13`, `Forest13`, `Hull13`, `Layer13`, `Matrix13`, `Mean13`, `Pack13`, `Page13`, `Paid13`, `Parent13`, `Path13`, `Permute13`, `Pin13`, `Plan13`, `Project13`, `Proof13`, `Radial13`, `Radix13`, `Rim13`, `Ring13`, `Roof13`, `Sample13`, `Sector13`, `Share13`, `SharpSound`, `Short13`, `Spread13`, `Sprint13`, `Step13`, `Trade13`

</details>

<details>
<summary>9d. Certificates of the classes (121 modules)</summary>

`Address26`, `Angles26P0`, `Angles26P1`, `BindMat`, `Book260Joined`, `Book261Joined`, `Box13`, `Charges13`, `Chord13`, `Consume13`, `Debit260Joined`, `Debit261Joined`, `Equate13`, `Fees260`, `Fees261`, `FullMatrix260`, `FullMatrix261`, `FullStock260`, `FullStock261`, `G2Build`, `G2Charges`, `G2Entry`, `G2Frame`, `G2Hue`, `G2Lane`, `G2Locate`, `G2Orient`, `G2Portrait`, `G2Pricing`, `G2Receipts`, `G2Rim`, `G2Select`, `G2Stamp`, `G2Survey`, `GStandard260`, `GStandard261`, `GVisit260All`, `GVisit261All`, `Gate13`, `Guide13`, `Issued13`, `Kit260`, `Kit260Index`, `Kit260Join`, `Kit261`, `Kit261Join`, `Locate260`, `Locate261`, `Mapped13`, `Orbit13`, `Orient260All`, `Orient261All`, `Outer26P0`, `Outer26P1`, `Outer26Pedge`, `Outer26Pfoldf`, `Outer26Pnear`, `Pane13`, `PaneLink`, `Pure13`, `QuickFaces`, `Radials26P0`, `Radials26P0Pilot`, `Radials26P1`, `Radials26P1Pilot`, `Ranks260All`, `Ranks261All`, `ReadPrice`, `Receipt13`, `Sectors260`, `Sectors261`, `SharpCore`, `Sheet260`, `Sheet261`, `Swift13`, `SwiftCorrect`, `Toll13`, `Track260`, `Track260Join`, `Track261`, `Track261Join`, `UseOrbit`, `UsePane`, `UseToll`, `Verges260`, `Verges261`, `Z26AxisMap`, `Z26BalGate`, `Z26BuyGate`, `Z26Deny13`, `Z26DuesGate`, `Z26DuesUse`, `Z26FaceBridge`, `Z26FitSpan`, `Z26GapDeny`, `Z26Goals`, `Z26Hue`, `Z26LaneSupport`, `Z26LegUse`, `Z26MarketRule`, `Z26RackCheck`, `Z26RackWay`, `Z26ReachGate`, `Z26RimReach13`, `Z26SectorRead`, `Z26SectorSlot`, `Z26SectorTrace`, `Z26SliceGate`, `Z26SlotClear`, `Z26TurnRay`, `Z26UseRay`, `bought26All260`, `bought26All261`, `dues26All260`, `dues26All261`, `marked26All260`, `marked26All261`, `moves26All260`, `moves26All261`, `tips26All260`, `tips26All261`

</details>

<details>
<summary>10a. The checker for the function of a face (127 modules)</summary>

`Alg13`, `Alg16`, `Align16`, `Angular13`, `Arc4`, `ArcAngle`, `ArcBound`, `ArcSpeed`, `Area13`, `Axis16`, `Batch16`, `BookContract16`, `BookRaw16`, `Borrow16`, `BorrowGate16`, `Box16`, `BoxGate16`, `Bridge16`, `Cache16`, `Capacity16`, `Cash16`, `ChordQ`, `ChordSum`, `Combine16`, `Contract13`, `Contract16`, `Core.Mixed`, `Corr16`, `Cuboid16`, `Dag16`, `DagRaw16`, `Deliver16`, `Div16`, `Edge`, `Entry34`, `Face13`, `FastBridge16`, `Faster`, `Field13`, `Full16`, `Gather16`, `Ge16`, `GenChunk`, `Geo`, `Gram16`, `Grid16`, `Header16`, `HitRails`, `Inherit16`, `Interval16`, `Key16`, `Knot13`, `Label`, `Lanes16`, `Linked16`, `Loss`, `Map16`, `Mask16`, `Memo16`, `Move16`, `Numbers`, `Ord16`, `Pages16`, `Parent16`, `Part16`, `Patch16`, `Pays16`, `Points16`, `Ports16`, `Projected`, `Pure16`, `Q13`, `QS16`, `R6.Jets`, `R6.Rail`, `RadialBank`, `Rat`, `RedArc`, `RedArcProof`, `RedGate`, `RedPage`, `RedPoint`, `Reuse16`, `Root4`, `Rounding4`, `Route16`, `RouteParent16`, `Same16`, `Scatter16`, `Share16`, `Shift13`, `Signed16`, `Site13`, `Skip16`, `Slab16`, `Sort16`, `Speed`, `Strip`, `Tag13`, `Tile16`, `TileSplit16`, `TiltBound`, `TiltBox`, `TiltCell`, `TiltClose`, `TiltCost`, `TiltFinish`, `TiltLink`, `TiltRoute`, `TiltSquare`, `TiltStock`, `Tips16`, `Trace13`, `Track13`, `Tree16`, `Trial16`, `Vector16`, `Vertex13`, `Vtx16`, `WeightGate16`, `Wheels16`, `Width13`, `Width16`, `Windows16`, `Wire16`, `WireFees16`, `X2Fold`

</details>

<details>
<summary>10b. The tables of the faces (30 modules)</summary>

`FP17`, `FacesPaid`, `Fan17`, `Fold17`, `FoldBridge`, `Gauge26`, `Gauge26All`, `Gauge26Link`, `Label26B`, `Label26C`, `Ledger26B`, `Ledger26C`, `Patches26B`, `Patches26C`, `PayRows26B`, `PayRows26C`, `Prices26B`, `Prices26C`, `Rail26A`, `Rail26B`, `Rail26C`, `RailJoin26A`, `Scheme26`, `Slice`, `Tables26Data`, `TablesBC`, `Tags17`, `Tariff26A`, `Tariff26B`, `Tariff26C`

</details>

<details>
<summary>10c. Partial triangulations and the steps of the search (35 modules)</summary>

`Archive`, `Base`, `Bridge`, `Core.Model`, `Core.Plain`, `Defs`, `Discharge`, `End`, `Extract`, `ExtractBad`, `Fold`, `FoldBase`, `Forest`, `Inline`, `InlineCore`, `KernelRfl`, `Keys`, `Legal`, `Local`, `Match`, `Payments`, `Pins`, `Price26`, `Reach`, `Residual`, `ResidualBits`, `Restore`, `RestoreNat`, `Search`, `Signals`, `Spread`, `Stubs`, `Transport`, `TwoKernels`, `Wide`

</details>

<details>
<summary>10d. Many branches at once (101 modules)</summary>

`After`, `Aggregate`, `Atlas`, `Authentication`, `Before`, `Build`, `Candidates`, `Capacity`, `CapacityAll`, `Caps`, `Card`, `Chunks`, `Close`, `CloseLabel`, `Cover`, `Diagnose`, `EdgeRead`, `Edit`, `Exclusion`, `FitSweep`, `Flags`, `Forced`, `ForcedAll`, `GateGuard`, `Growth`, `Guarded`, `High`, `Hygiene`, `InitPass`, `Insert`, `Labels`, `Layout`, `Limb`, `Linear`, `Link`, `Lookup`, `Matrix`, `NextView`, `OneHot`, `Open`, `Options`, `Output`, `Pairs`, `Peel`, `Population`, `Post`, `Quota`, `RawGuards`, `Relay`, `RelayExit`, `RelayOne`, `RelayRun`, `RelayStamp`, `Room`, `RootWords`, `Route`, `RunProof`, `Safety`, `Sim`, `SimInsert`, `Slot`, `SlotAt`, `Split`, `Stage`, `StarArchive`, `StarBank`, `StarBytes`, `StarCenter`, `StarChecks`, `StarCycle`, `StarDigit`, `StarExclusion`, `StarGroup`, `StarLimb`, `StarLink`, `StarLookup`, `StarMask`, `StarMeaning`, `StarNet`, `StarPlace`, `StarRadius`, `StarRead`, `StarSettle`, `StarStrip`, `StarTrail`, `StarWalk`, `StarWord`, `Store`, `Stripe`, `Sums`, `Survive`, `Touch`, `Transpose`, `TreeCount`, `Trial`, `Upper`, `VBill`, `Verify`, `Visit`, `Widen`, `Width`

</details>

<details>
<summary>10e. Holes, first star and mirror image (26 modules)</summary>

`ClassEnd`, `GeoAtlas`, `GeoCanonical`, `GeoChart`, `GeoDead`, `GeoFan`, `GeoFormat`, `GeoFront`, `GeoInk`, `GeoLaw`, `GeoMatch`, `GeoNumber`, `GeoOrder`, `GeoPaint`, `GeoPatch`, `GeoPin`, `GeoReady`, `GeoRim`, `GeoRings`, `GeoRoot`, `GeoSeal`, `GeoSelect`, `GeoSite`, `GeoSlot`, `GeoTopo`, `GeoTrace`

</details>

<details>
<summary>10f. Search with prices of the stars (39 modules)</summary>

`DoubleBook`, `DoubleContract`, `DoubleCount`, `DoubleDebit`, `DoubleLine`, `DoubleMove`, `DoubleNeed`, `DoubleRoom`, `DoubleTiles`, `OptBill`, `OptBlend`, `OptCache`, `OptEdges`, `OptEnd`, `OptExit`, `OptFast`, `OptJoint`, `OptMarks`, `OptMemo`, `OptMixed`, `OptNibble`, `OptQ`, `OptRead`, `OptRise`, `OptSelect`, `OptSource`, `OptSwap`, `OptUnlock`, `SingleBook`, `SingleContract`, `SingleCount`, `SingleDebit`, `SingleLine`, `SingleMove`, `SingleNeed`, `SingleRoom`, `SingleTiles`, `YSparse`, `YSparseLaw`

</details>

<details>
<summary>10g. The results of the search (21 modules)</summary>

`FoldClasses26`, `G2Collected`, `Issued`, `Pilot.Initial`, `Pilot.Join`, `Pilot.Pay`, `Pilot.Wheel`, `Relabel`, `Scan26.Cover`, `Scan26.DoubleCore`, `Scan26.DoubleLaw`, `Scan26.DoublePool`, `Scan26.DoublePrefix`, `Scan26.Empty`, `Scan26.Fast`, `Scan26.Roots`, `Scan26.SingleCore`, `Scan26.SingleLaw`, `Scan26.SinglePool`, `Scan26.SinglePrefix`, `Scan26.Slices`

</details>

<details>
<summary>10h. The copy of the search for two vertices of degree eight (166 modules)</summary>

All modules of the folder [T26/Twin](T26/Twin). They have the names of the modules of the topics 10c to 10g of which they are copies, with the prefix `Twin.`. Without a counterpart are `Twin.Entry` and `Twin.Free`.

</details>

<details>
<summary>11. Single triangulations (33 modules)</summary>

`BindCode`, `BindWindow`, `LabelBridge`, `LabelClose`, `LabelCore`, `LabelDeletes`, `LabelLaw`, `LabelLedger`, `LabelMap`, `LabelSum`, `Maps26.All`, `Maps26.Check`, `Maps26.Core`, `Maps26.Join`, `Maps26.Keys`, `MixNat`, `MixNatProof`, `Mixed`, `MixedProof`, `Plain`, `PlainClose`, `PlainDeletes`, `PlainProof`, `Plainedge1`, `PlainnearA`, `QBit`, `QBlock`, `QCheck`, `QLegacy`, `QPublic`, `Quick`, `QuickProof`, `X3Route`

</details>

<details>
<summary>12a. Boxes: the inequality and the arithmetic (260 modules)</summary>

`Adjust`, `AggReady`, `AggStep`, `Angles4`, `AuxRad`, `Axes4`, `Axis4`, `AxisBlock`, `B4`, `Balance4`, `BankFast`, `Bill`, `BillFields`, `Binder4`, `Bit4`, `Block4`, `Blocks`, `BreakAt`, `BreakAway`, `BreakEnds`, `BreakPaid`, `BreakRat`, `BreakSum`, `Breaks4`, `Bridge4`, `Charges4`, `Check`, `Chunk4`, `Cleared4`, `Coeff4`, `Column4`, `ColumnAng`, `ColumnBill`, `ColumnCorner`, `ColumnCuts`, `ColumnDot`, `ColumnEnd`, `ColumnGrid`, `ColumnNode`, `ColumnPay`, `ColumnReal`, `ColumnSize`, `ColumnSum`, `ColumnTags`, `Common4`, `Compare4`, `Core.Charge`, `Coupled`, `CoupledVec`, `Dart4`, `Dchord`, `Dcompute`, `Ddecode`, `Debt`, `Deck4`, `DeckD`, `DeckI`, `DeckQ`, `DeckS`, `Dense32`, `DenseCheck`, `DenseDecode`, `DenseLower`, `DenseOuter`, `DensePack`, `DensePaid`, `DenseReal`, `DenseShared`, `Digits`, `Dmax`, `Dmix`, `Dshared`, `Dstep`, `Earned4`, `Edges`, `Endpoint4`, `Fast`, `Fee4`, `Fees4`, `Field4`, `FixAlpha`, `FixArcRange`, `FixArcSeries`, `FixBase`, `FixInverse`, `FixInvoice`, `FixJet`, `FixMul`, `FixReceipt`, `FixRoot`, `FixShape`, `FixSquare`, `FixedRadial`, `Frame`, `Gate4`, `GateJet`, `Grip4`, `GripA`, `GripBox`, `GripD`, `GripGate`, `GripJ`, `GripJoin`, `GripRow`, `Guard4`, `GuardAgg`, `GuardFix`, `GuardRow`, `GuardTicket`, `Harm`, `HarmData`, `Harmonic4`, `High4`, `Interval4`, `Inverses`, `IvCosts`, `JetAudit`, `JetComplete`, `JetCost`, `JetFixed`, `JetFlip`, `JetGuard`, `JetLayout`, `JetLift`, `JetMain`, `JetP`, `JetProj`, `JetRanges`, `JetRegion`, `JetRegular`, `JetShape`, `JetTabOK`, `JetTables`, `JetWeighted`, `JetWithin`, `JumpBlock`, `JumpBound`, `JumpCore`, `JumpLine`, `JumpMesh`, `JumpRamp`, `Key4`, `Knot23`, `KnotDelta`, `KnotDone`, `KnotRules`, `KnotTest`, `LaneAngles`, `LaneBill`, `LaneBranch`, `LaneCharge`, `LaneCurves`, `LaneNormalize`, `LanePenalty`, `LanePhysical`, `LaneSlack`, `LaneSlice`, `LaneSupport`, `LaneSurface`, `Lanes`, `Levels4`, `Lift5`, `Line4`, `LineEnc`, `LineJet`, `LinkBase4`, `Live4`, `Local4`, `LocalRows`, `Match4`, `Matrix4`, `Naturals`, `NetBox4`, `NetGeo4`, `NetStamp4`, `Normal4`, `Oct4`, `Offsets4`, `OuterRow`, `Overlay4`, `Own4`, `Pack4`, `PackedMax`, `PadCell4`, `PairMask`, `ParallelPay`, `PinMain`, `Pins4`, `Point`, `Poly`, `Pool5`, `PriceId4`, `Quad4`, `Rad32`, `RadLower`, `RadPack`, `RadReal`, `RawAngle`, `RawBill`, `RawBox`, `RawCost`, `RawEncl`, `RawGate`, `RawGeo`, `RawIV`, `RawJump`, `RawLine`, `RawOwn`, `RawPaid`, `RawSides`, `RealRoot`, `Receipt`, `Regroup4`, `Roles`, `Roll`, `RootSpot`, `RouteSound4`, `RowBill`, `Safe4`, `ScalarOct4`, `ScalarTerm4`, `Select4`, `Send4`, `Shift`, `Single4`, `Sizes128`, `SizesPages`, `Skip4`, `Slots4`, `Smooth23`, `Sp4`, `Sparse4`, `SpinSet`, `Spot4`, `SpotPrice`, `SpotRows`, `Strip4`, `Sum4`, `Ticket4`, `Tile4`, `TopN`, `Tree`, `TreeLink4`, `TreeNet4`, `TreeSound4`, `Trilinear`, `Turns4`, `UnitG`, `ValidBill`, `Validate4`, `Wave4`, `WaveBounds`, `WaveJoin`, `WaveMesh`, `WaveP`, `WaveParts`, `WaveRead`, `WaveSpan`, `WaveTest`, `Window`

</details>

<details>
<summary>12b. Boxes: the function of a face on a grid (113 modules)</summary>

`AllBeta11`, `Beta11`, `FaceSum9`, `GeoAngle10`, `GeoAxis10`, `GeoBlock10`, `GeoCheck10`, `GeoCos10`, `GeoCurve10`, `GeoFee10`, `GeoFinal10`, `GeoHeight10`, `GeoNodes10`, `GeoPack10`, `GeoTables10`, `GeoTile10`, `Hint10`, `Hint11`, `Knots11`, `Lazy`, `LazyEq`, `LoadL11`, `LoadR11`, `LoadU10`, `NodeAnalysis9`, `NodeApprox10`, `NodeBeta9`, `NodeBetaBlock10`, `NodeBlock9`, `NodeBoost10`, `NodeBound10`, `NodeBox10`, `NodeCaps10`, `NodeChild9`, `NodeCube10`, `NodeCurve9`, `NodeData10`, `NodeDead9`, `NodeDigits10`, `NodeEncode10`, `NodeError10`, `NodeExact10`, `NodeExpand10`, `NodeFan10`, `NodeFee10`, `NodeFeeCaps10`, `NodeFlagConst9`, `NodeFlags9`, `NodeFlat10`, `NodeGet10`, `NodeGram9`, `NodeGrid9`, `NodeHintProof10`, `NodeHop10`, `NodeInterp10`, `NodeJoint10`, `NodeK9`, `NodeLanes10`, `NodeLayout10`, `NodeLeg10`, `NodeLift10`, `NodeLift9`, `NodeLimits10`, `NodeLower9`, `NodeMask10`, `NodeNine9`, `NodePerm10`, `NodePitch9`, `NodePlaced10`, `NodePlan10`, `NodePlane10`, `NodePrice10`, `NodeRange9`, `NodeRaw10`, `NodeRead10`, `NodeReady10`, `NodeReal10`, `NodeRetry10`, `NodeRoot9`, `NodeRow10`, `NodeRule10`, `NodeScalar10`, `NodeScores10`, `NodeShape10`, `NodeSide10`, `NodeSlack10`, `NodeSorted10`, `NodeSpread10`, `NodeSum10`, `NodeTail10`, `NodeTensor10`, `NodeTest9`, `NodeToAxis10`, `NodeTuned10`, `NodeTwin10`, `NodeUnpack10`, `NodeValue9`, `NodeVisit10`, `NodeWalkProof10`, `NodeWidth10`, `NodeZ10`, `Quick11`, `Rail11`, `Rat11`, `Rated`, `Rec10`, `Sample11`, `Scalar11`, `Swift`, `SwiftEdge`, `SwiftOK`, `SwiftReal`, `Walk10`

</details>

<details>
<summary>12c. Assembly of the boxes and of the proof (23 modules)</summary>

`BoxCore`, `BoxFast`, `BoxImage`, `BoxJoin`, `BoxList`, `BoxPay`, `BoxRoutes`, `BoxShelf`, `BoxWhole`, `NetPaid8`, `PaidRoutes8`, `Payment8`, `R6.ActualRun`, `R6.Assembly`, `R6.Common`, `R6.Dag`, `R6.End4`, `R6.Finish`, `R6.Ledger`, `R6.Perm`, `R6.Reduce`, `Registry8`, `Wrap8`

</details>

