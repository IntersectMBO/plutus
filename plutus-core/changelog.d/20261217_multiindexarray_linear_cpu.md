### Changed

- The CPU cost of `multiIndexArray` is linear in the number of indices: its `quadratic_in_y` model now has a zero squared coefficient, and the line is fitted so that the charge is at least the measured time of every benchmark, excluding the call overhead.
