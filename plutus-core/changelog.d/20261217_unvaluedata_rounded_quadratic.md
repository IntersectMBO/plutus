### Changed

- The CPU cost model of `unValueData` is fitted with its squared coefficient fixed at the whole picosecond it is rounded to, and with an intercept and slope that charge every benchmarked input at least its measured time net of the call overhead.
