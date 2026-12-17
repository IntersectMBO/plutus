### Changed

- The CPU cost of `unValueData` is linear in the number of `Data` nodes: its `quadratic_in_x` model now has a zero squared coefficient and charges every benchmarked input at least its measured time net of the call overhead.
