### Changed

- The CPU cost model of `unValueData` was refitted: its squared coefficient is first rounded up to 1 ps, and the other two coefficients are then chosen so that the charge is at least the measured time of every benchmark, excluding the call overhead. Inputs with five or more `Data` nodes now cost less.
