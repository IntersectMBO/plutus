// Shared utilities for Plutus Cost Model Visualization

/**
 * Parse CSV data from benching-conway.csv
 * Format: benchmark,t,t.mean.lb,t.mean.ub,t.sd,t.sd.lb,t.sd.ub
 * Where benchmark is FunctionName/Arg1/Arg2/.../ArgN
 * Returns array of objects: { function, args: [arg1, arg2, ...], time }
 */
function parseCSV(csvText) {
  const lines = csvText.trim().split('\n');
  const results = [];

  for (const line of lines) {
    const trimmedLine = line.trim();
    // Skip comments and header
    if (!trimmedLine || trimmedLine.startsWith('#') || trimmedLine.startsWith('benchmark')) {
      continue;
    }

    const parts = trimmedLine.split(',');
    if (parts.length < 2) continue;

    const pathParts = parts[0].trim().split('/');
    const functionName = pathParts[0];
    const args = pathParts.slice(1).map(arg => parseFloat(arg));

    // Second column is 't' (mean execution time in seconds)
    const timeSeconds = parseFloat(parts[1].trim());

    if (!isNaN(timeSeconds)) {
      // Convert from seconds to nanoseconds
      const timeNanoseconds = timeSeconds * 1e9;
      results.push({ function: functionName, args, time: timeNanoseconds });
    }
  }

  return results;
}

/**
 * Filter parsed CSV data for a specific function
 */
function filterByFunction(parsedData, functionName) {
  return parsedData.filter(row => row.function === functionName);
}

/**
 * Calculate overhead from Nop benchmarks
 * Returns a map of arity -> overhead (in nanoseconds)
 * Nop benchmarks are named Nop1b, Nop2b, Nop3b, etc. where the number indicates arity
 */
function calculateOverhead(parsedData) {
  const overheadMap = {};

  // Match Nop functions: Nop1o, Nop2o, Nop3o, etc. (Opaque args, matching R's models.R)
  const nopPattern = /^Nop(\d+)o$/;

  for (const row of parsedData) {
    const match = row.function.match(nopPattern);
    if (match) {
      const arity = parseInt(match[1], 10);
      if (!overheadMap[arity]) {
        overheadMap[arity] = [];
      }
      overheadMap[arity].push(row.time);
    }
  }

  // Calculate average for each arity
  const result = {};
  for (const [arity, times] of Object.entries(overheadMap)) {
    const avg = times.reduce((sum, t) => sum + t, 0) / times.length;
    result[arity] = avg;
  }

  return result;
}

/**
 * Cost model evaluators
 * Each function takes coefficients object and args array
 * Supports both c0/c1/c2 and intercept/slope naming conventions
 */
const CostModelEvaluators = {
  constant_cost: (coeffs, args) => {
    return coeffs.c0 || coeffs.intercept || 0;
  },

  linear_in_x: (coeffs, args) => {
    const c0 = coeffs.c0 || coeffs.intercept || 0;
    const c1 = coeffs.c1 || coeffs.slope || 0;
    return c0 + c1 * args[0];
  },

  linear_in_y: (coeffs, args) => {
    const c0 = coeffs.c0 || coeffs.intercept || 0;
    const c1 = coeffs.c1 || coeffs.slope || 0;
    return c0 + c1 * args[1];
  },

  linear_in_z: (coeffs, args) => {
    const c0 = coeffs.c0 || coeffs.intercept || 0;
    const c1 = coeffs.c1 || coeffs.slope || 0;
    return c0 + c1 * args[2];
  },

  quadratic_in_x: (coeffs, args) => {
    const x = args[0];
    return (coeffs.c0 || 0) + (coeffs.c1 || 0) * x + (coeffs.c2 || 0) * x * x;
  },

  quadratic_in_y: (coeffs, args) => {
    const y = args[1];
    return (coeffs.c0 || 0) + (coeffs.c1 || 0) * y + (coeffs.c2 || 0) * y * y;
  },

  quadratic_in_z: (coeffs, args) => {
    const z = args[2];
    return (coeffs.c0 || 0) + (coeffs.c1 || 0) * z + (coeffs.c2 || 0) * z * z;
  },

  linear_in_xy: (coeffs, args) => {
    return (coeffs.c0 || 0) + (coeffs.c1 || 0) * args[0] + (coeffs.c2 || 0) * args[1];
  },

  linear_in_xz: (coeffs, args) => {
    return (coeffs.c0 || 0) + (coeffs.c1 || 0) * args[0] + (coeffs.c2 || 0) * args[2];
  },

  linear_in_yz: (coeffs, args) => {
    return (coeffs.c0 || 0) + (coeffs.c1 || 0) * args[1] + (coeffs.c2 || 0) * args[2];
  },

  added_sizes: (coeffs, args) => {
    // added_sizes models cost as linear in sum of sizes
    const sum = args.reduce((a, b) => a + b, 0);
    const c0 = coeffs.c0 || coeffs.intercept || 0;
    const c1 = coeffs.c1 || coeffs.slope || 0;
    return c0 + c1 * sum;
  },

  multiplied_sizes: (coeffs, args) => {
    // multiplied_sizes models cost as linear in product of sizes
    const product = args.reduce((a, b) => a * b, 1);
    const c0 = coeffs.c0 || coeffs.intercept || 0;
    const c1 = coeffs.c1 || coeffs.slope || 0;
    return c0 + c1 * product;
  },

  min_size: (coeffs, args) => {
    const min = Math.min(...args);
    const c0 = coeffs.c0 || coeffs.intercept || 0;
    const c1 = coeffs.c1 || coeffs.slope || 0;
    return c0 + c1 * min;
  },

  max_size: (coeffs, args) => {
    const max = Math.max(...args);
    const c0 = coeffs.c0 || coeffs.intercept || 0;
    const c1 = coeffs.c1 || coeffs.slope || 0;
    return c0 + c1 * max;
  },

  linear_in_max_yz: (coeffs, args) => {
    const max_yz = Math.max(args[1], args[2]);
    return (coeffs.c0 || 0) + (coeffs.c1 || 0) * args[0] + (coeffs.c2 || 0) * max_yz;
  },

  linear_in_x_and_y: (coeffs, args) => {
    const intercept = coeffs.intercept || coeffs.c0 || 0;
    const slope1 = coeffs.slope1 || coeffs.c1 || 0;
    const slope2 = coeffs.slope2 || coeffs.c2 || 0;
    return intercept + slope1 * args[0] + slope2 * args[1];
  },

  const_above_diagonal: (coeffs, args) => {
    // Above diagonal: x < y, return constant
    // Below/on diagonal: x >= y, use inner model
    if (args[0] < args[1]) {
      return coeffs.constant || 0;
    }
    // Use inner model
    const innerModel = coeffs.model;
    if (innerModel && CostModelEvaluators[innerModel.type]) {
      return CostModelEvaluators[innerModel.type](innerModel.arguments, args);
    }
    return 0;
  },

  const_below_diagonal: (coeffs, args) => {
    // Below diagonal: x > y, return constant
    // Above/on diagonal: x <= y, use inner model
    if (args[0] > args[1]) {
      return coeffs.constant || 0;
    }
    // Use inner model
    const innerModel = coeffs.model;
    if (innerModel && CostModelEvaluators[innerModel.type]) {
      return CostModelEvaluators[innerModel.type](innerModel.arguments, args);
    }
    return 0;
  },

  // c00 + c10*x + c01*y + c11*x*y, the coefficient names the JSON uses
  // (TwoVariableWithInteractionFunction in CostingFun.Core).
  with_interaction_in_x_and_y: (coeffs, args) => {
    return (coeffs.c00 ?? 0)
      + (coeffs.c10 ?? 0) * args[0]
      + (coeffs.c01 ?? 0) * args[1]
      + (coeffs.c11 ?? 0) * args[0] * args[1];
  },

  linear_in_u: (coeffs, args) => {
    // linear_in_u is linear in the fourth argument (args[3])
    // The "u" refers to the fourth parameter's cost stream
    const c0 = coeffs.c0 ?? coeffs.intercept ?? 0;
    const c1 = coeffs.c1 ?? coeffs.slope ?? 0;
    const u = args.length > 3 ? args[3] : 0;
    return c0 + c1 * u;
  }
};

/**
 * Evaluate cost model for given arguments
 * Returns cost in picoseconds
 */
function evaluateCostModel(modelType, coefficients, args) {
  const evaluator = CostModelEvaluators[modelType];
  if (!evaluator) {
    console.error(`Unsupported cost model type: ${modelType}`);
    return null;
  }

  try {
    return evaluator(coefficients, args);
  } catch (error) {
    console.error(`Error evaluating cost model: ${error}`);
    return null;
  }
}

/**
 * Extract cost model from builtinCostModelE.json for a specific function
 * Returns { modelType, coefficients } or null if not found
 */
function extractCostModel(costModelJson, functionName) {
  // The JSON structure is: { functionName: { cpu: { type: "...", arguments: ... } } }
  if (!costModelJson[functionName]) {
    console.error(`Function ${functionName} not found in cost model`);
    return null;
  }

  const cpuModel = costModelJson[functionName].cpu;
  if (!cpuModel) {
    console.error(`CPU model not found for ${functionName}`);
    return null;
  }

  // Handle different argument formats
  let coefficients = {};
  if (typeof cpuModel.arguments === 'number') {
    // For constant_cost, arguments is just a number
    coefficients.c0 = cpuModel.arguments;
  } else if (typeof cpuModel.arguments === 'object') {
    // For other models, arguments is an object with coefficients
    coefficients = cpuModel.arguments;
  }

  return {
    modelType: cpuModel.type,
    coefficients: coefficients
  };
}

/**
 * Generate model predictions for the same input points as benchmark data
 * Returns array of { args, predictedTime } where predictedTime is in nanoseconds
 *
 * Note: The cost model represents NET cost (after overhead subtraction during fitting).
 * To compare with benchmark data, we need to add the overhead back.
 */
function generateModelPredictions(benchmarkData, costModel, overhead) {
  if (!costModel) return [];

  const predictions = [];

  for (const dataPoint of benchmarkData) {
    const costPicoseconds = evaluateCostModel(
      costModel.modelType,
      costModel.coefficients,
      dataPoint.args
    );

    if (costPicoseconds !== null) {
      // Convert picoseconds to nanoseconds
      const costNanoseconds = costPicoseconds / 1000;

      // Add overhead to get total predicted time (to match benchmark measurements)
      const totalTime = costNanoseconds + (overhead || 0);

      predictions.push({
        args: dataPoint.args,
        predictedTime: totalTime
      });
    }
  }

  return predictions;
}

// The model of a two-argument builtin as a translucent surface over the plane the
// benchmark points span.
function modelSurfaceTrace(model, points, overhead, options = {}) {
  const { xLog = false, xSteps = 40, ySteps = 20, name = 'Model surface' } = options;
  const xs = points.map(p => p.args[0]);
  const ys = points.map(p => p.args[1]);
  const spread = (lo, hi, n, log) => {
    if (log) {
      lo = Math.max(lo, 1);
      const a = Math.log(lo), b = Math.log(hi);
      return Array.from({ length: n }, (_, i) => Math.exp(a + (b - a) * i / (n - 1)));
    }
    return Array.from({ length: n }, (_, i) => lo + (hi - lo) * i / (n - 1));
  };
  const xGrid = spread(Math.min(...xs), Math.max(...xs), xSteps, xLog);
  const distinctY = [...new Set(ys)].sort((a, b) => a - b);
  const yGrid = distinctY.length <= ySteps
    ? distinctY
    : spread(Math.min(...ys), Math.max(...ys), ySteps, false);
  return {
    type: 'surface',
    name,
    x: xGrid,
    y: yGrid,
    z: yGrid.map(y => xGrid.map(x => modelCharge(model, [x, y], overhead))),
    opacity: 0.35,
    colorscale: [[0, '#E53E3E'], [1, '#E53E3E']],
    showscale: false,
    showlegend: true,
    hovertemplate: '%{x:.3s}, %{y}<br>charged %{z:.3s} ns<extra></extra>'
  };
}

// Markup for one row of radio buttons: a label, then one `<label><input></label>` per
// option.
function radioGroup(title, name, options, selected) {
  return `<span class="radio-title">${title}</span>` + options.map(([value, text]) =>
    `<label class="radio"><input type="radio" name="${name}" value="${value}"` +
    `${value === selected ? ' checked' : ''}> ${text}</label>`).join('');
}

// How the pages draw a two-argument model: not at all, as a red cross at every benchmark
// point, or as the surface of `modelSurfaceTrace`.
let modelDisplay = 'surface';

// Replace the page's "show model" checkbox with the Hidden / Points / Surface radio group
// and re-render on change.
function setupModelDisplay(rerender) {
  const showModel = document.getElementById('show-model');
  if (!showModel) return;
  const group = showModel.closest('.control-group');
  group.classList.add('radio-group');
  group.innerHTML = radioGroup('Cost model:', 'model-display',
    [['hidden', 'Hidden'], ['points', 'Points'], ['surface', 'Surface']], modelDisplay);
  group.querySelectorAll('input[name="model-display"]').forEach(r =>
    r.addEventListener('change', e => { modelDisplay = e.target.value; rerender(); }));
}

// The model's trace for a two-argument page, or null when the model is hidden or missing.
function modelTrace3d(model, points, overhead, options = {}) {
  const { xLog = false, hover } = options;
  if (!model || modelDisplay === 'hidden') return null;
  if (modelDisplay === 'surface') return modelSurfaceTrace(model, points, overhead, { xLog });
  const trace = {
    x: points.map(d => d.args[0]),
    y: points.map(d => d.args[1]),
    z: points.map(d => modelCharge(model, d.args, overhead)),
    mode: 'markers',
    type: 'scatter3d',
    name: 'Model Predictions',
    marker: { size: 4, color: '#E53E3E', opacity: 0.6, symbol: 'x' }
  };
  if (hover) trace.hovertemplate = hover;
  return trace;
}

// A model's predicted total time in nanoseconds for one benchmark point, overhead
// included, or null when it cannot be evaluated.
function modelCharge(model, args, overhead) {
  if (!model) return null;
  const ps = evaluateCostModel(model.modelType, model.coefficients, args);
  return ps === null ? null : ps / 1000 + overhead;
}

function median(values) {
  if (values.length === 0) return 0;
  const sorted = [...values].sort((a, b) => a - b);
  const middle = Math.floor(sorted.length / 2);
  return sorted.length % 2 ? sorted[middle] : (sorted[middle - 1] + sorted[middle]) / 2;
}

/**
 * One info-panel block per fit: the charge line, then how many points the model over- and
 * undercharges, with the median and worst factor on each side. An overcharge is charged /
 * measured, an undercharge measured / charged.
 */
function renderFitSummary(model, shipped, points, overhead, terms) {
  const element = document.getElementById('fit-comparison');
  if (!model) {
    element.textContent = 'Cost model not available';
    return;
  }

  const name = model === shipped ? 'Shipped model' : 'Edited coefficients';
  const c = model.coefficients;
  const over = [];
  const under = [];
  for (const point of points) {
    const predicted = modelCharge(model, point.args, overhead);
    if (!Number.isFinite(predicted)) {
      element.textContent = 'Cost model cannot be evaluated';
      return;
    }
    if (predicted >= point.time) over.push(predicted / point.time);
    else under.push(predicted > 0 ? point.time / predicted : Infinity);
  }
  const fmt = value => value.toLocaleString('en-US', { maximumFractionDigits: 0 });
  const charge = terms && model.modelType === 'multiplied_sizes'
    ? `${fmt(c.intercept)} + ${fmt(c.slope)}·${terms.join('·')}`
    : formatModelFormula(model.modelType, c, false);
  const total = points.length;
  const count = xs => `${xs.length} &middot; ${total ? Math.round(100 * xs.length / total) : 0}%`;
  const factor = (xs, pick) => {
    if (!xs.length) return '&mdash;';
    const value = pick(xs);
    return Number.isFinite(value) ? `${value.toFixed(2)}x` : '&infin;';
  };
  element.innerHTML = `
    <p><strong>${name}</strong></p>
    <dl>
      <dt>Charge (ps):</dt>
      <dd class="fit-charge"></dd>
    </dl>
    <table class="fit-table">
      <thead>
        <tr>
          <th></th>
          <th title="Points charged at least what they measured; the factor is charged / measured.">Overcharged</th>
          <th title="Points charged less than they measured; the factor is measured / charged.">Undercharged</th>
        </tr>
      </thead>
      <tbody>
        <tr><th>Points</th><td>${count(over)}</td><td>${count(under)}</td></tr>
        <tr><th>Median</th><td>${factor(over, median)}</td><td>${factor(under, median)}</td></tr>
        <tr><th>Worst</th><td>${factor(over, xs => Math.max(...xs))}</td><td>${factor(under, xs => Math.max(...xs))}</td></tr>
      </tbody>
    </table>`;
  element.querySelector('.fit-charge').textContent = charge;
}


// Nested models, such as ValueContains, keep their type and structure when edited.
function coefficientFields(coefficients, prefix = []) {
  return Object.entries(coefficients).flatMap(([key, value]) => {
    const path = [...prefix, key];
    if (typeof value === 'number') return [{ path, value }];
    if (value && typeof value === 'object') return coefficientFields(value, path);
    return [];
  });
}

function renderCoefficientEditor(shipped, onChange) {
  const editor = document.getElementById('coefficient-editor');
  const controls = document.getElementById('info-model-coefficients');
  controls.replaceChildren();
  editor.hidden = !shipped;
  if (!shipped) return;

  const fields = coefficientFields(shipped.coefficients);
  editor.hidden = fields.length === 0;
  if (editor.hidden) return;

  const inputs = fields.map(({ path, value }) => {
    const label = path.filter(key => key !== 'arguments').join('.');
    const row = document.createElement('div');
    row.className = 'coefficient-row';
    row.innerHTML = `
      <span class="coefficient-name"></span>
      <span class="coefficient-controls">
        <button type="button" class="step">&minus;%</button>
        <input type="number" step="1">
        <button type="button" class="step">+%</button>
      </span>`;
    row.querySelector('.coefficient-name').textContent = label;
    const input = row.querySelector('input');
    const [lower, raise] = row.querySelectorAll('button');
    input.value = value;
    if (value >= 0) input.min = 0;
    input.setAttribute('aria-label', label);

    function validInput() {
      return Number.isSafeInteger(input.valueAsNumber) && input.validity.valid;
    }
    controls.appendChild(row);

    function bump(direction, event) {
      const current = validInput() ? input.valueAsNumber : value;
      const share = event.shiftKey ? 0.1 : event.altKey ? 0.001 : 0.01;
      const delta = Math.max(1, Math.round(Math.abs(current) * share));
      const stepped = current + direction * delta;
      const next = input.min ? Math.max(Number(input.min), stepped) : stepped;
      if (!Number.isSafeInteger(next)) return;
      input.value = next;
      update();
    }

    const stepTitle = 'by 1% (at least 1 ps; Shift: 10%, Alt: 0.1%)';
    lower.title = `Lower ${label} ${stepTitle}`;
    raise.title = `Raise ${label} ${stepTitle}`;
    lower.addEventListener('click', event => bump(-1, event));
    raise.addEventListener('click', event => bump(1, event));
    input.addEventListener('input', update);
    input.addEventListener('keydown', event => {
      if (event.key !== 'ArrowUp' && event.key !== 'ArrowDown') return;
      event.preventDefault();
      bump(event.key === 'ArrowUp' ? 1 : -1, event);
    });
    input.addEventListener('blur', () => {
      if (!validInput()) input.value = value;
    });
    return input;
  });

  function update() {
    const coefficients = structuredClone(shipped.coefficients);
    let changed = false;
    fields.forEach(({ path, value }, i) => {
      const edited = inputs[i].valueAsNumber;
      if (!inputs[i].validity.valid || !Number.isSafeInteger(edited) || edited === value) return;
      const parent = path.slice(0, -1).reduce((object, key) => object[key], coefficients);
      parent[path.at(-1)] = edited;
      changed = true;
    });
    onChange(changed ? { ...shipped, coefficients } : shipped);
  }

  document.getElementById('reset-coefficients').onclick = () => {
    fields.forEach(({ value }, i) => { inputs[i].value = value; });
    onChange(shipped);
  };
}

function mountInfoPanel(argumentLabels) {
  document.querySelector('.info-panel').innerHTML = `
    <h3>Plot Information</h3>

    <div class="info-section">
      <dl>
        <dt>Data points:</dt><dd id="info-data-points">-</dd>
        ${argumentLabels.map((label, i) => label
          ? `<dt>${label}:</dt><dd id="info-argument-${i}">-</dd>` : '').join('')}
        <dt>Time range:</dt><dd id="info-time-range">-</dd>
        <dt>Overhead:</dt><dd id="info-overhead">-</dd>
      </dl>
    </div>

    <div class="info-section">
      <h3>Model against the benchmark</h3>
      <div id="fit-comparison">-</div>
      <p class="fit-description">
        The graph and fit table add the overhead to the model charge before comparing it with measurements.
      </p>
    </div>

    <div class="info-section">
      <dl>
        <dt>Model type:</dt><dd id="info-model-type">-</dd>
        <dt>Model formula:</dt><dd id="info-model-formula">-</dd>
      </dl>
      <div id="coefficient-editor" hidden>
        <h4>Coefficients (editable)</h4>
        <div id="info-model-coefficients"></div>
        <button type="button" class="secondary" id="reset-coefficients">Reset to shipped</button>
      </div>
    </div>

    <div class="info-section">
      <dl id="info-data-sources"></dl>
    </div>`;
}

function updateBenchmarkInfo(benchmarkData, overhead, arity, argumentLabels) {
  const { dataPoints, timeRange } = calculateStats(benchmarkData);
  document.getElementById('info-data-points').textContent = dataPoints;
  document.getElementById('info-time-range').textContent = timeRange;
  document.getElementById('info-overhead').textContent = overhead > 0
    ? `${overhead.toFixed(2)} ns (arity ${arity})`
    : 'Not calculated';
  argumentLabels.forEach((label, i) => {
    if (!label) return;
    const sizes = benchmarkData.map(point => point.args[i]).filter(Number.isFinite);
    document.getElementById(`info-argument-${i}`).textContent = sizes.length
      ? `${Math.min(...sizes)} - ${Math.max(...sizes)}`
      : 'Not available';
  });
}

function setTimeAxisRange(axis, times, mode) {
  const finite = times.filter(Number.isFinite);
  if (!finite.length) return;
  const max = Math.max(...finite);
  const min = Math.min(...finite);
  const padding = Math.max(1, (max - min) * 0.1);
  axis.range = mode === 'zero' ? [0, Math.max(1, max * 1.1)] : [min - padding, max + padding];
}

const PLOT_CONFIG = {
  responsive: true,
  displayModeBar: true,
  displaylogo: false,
  modeBarButtonsToRemove: ['lasso2d', 'select2d']
};

function plotReact(id, traces, layout) {
  const container = document.getElementById(id);
  if (!container.data) container.replaceChildren();
  Plotly.react(container, traces, layout, PLOT_CONFIG);
}

function setupTwoDimensionalPage({ slug, functionName, costModelName, arity, xArg, xLabel, modelLines }) {
  const argumentLabels = [];
  argumentLabels[xArg] = `${xLabel} range`;
  let data;
  let showModel = true;
  let yAxisMode = 'zero';

  function renderPlot() {
    if (!data) return;
    const { benchmarkData, modelPredictions } = data;
    const traces = [{
      x: benchmarkData.map(point => point.args[xArg]),
      y: benchmarkData.map(point => point.time),
      type: 'scatter',
      mode: 'markers',
      name: 'Benchmark Data',
      marker: { size: 6, color: '#0033AD', opacity: 0.7 }
    }];
    if (showModel && modelPredictions.length) {
      const points = modelLines
        ? [...modelPredictions].sort((a, b) => a.args[xArg] - b.args[xArg])
        : modelPredictions;
      traces.push({
        x: points.map(point => point.args[xArg]),
        y: points.map(point => point.predictedTime),
        type: 'scatter',
        mode: modelLines ? 'lines+markers' : 'markers',
        name: 'Model Predictions',
        line: { color: '#E53E3E', width: 2 },
        marker: { size: 6, color: '#E53E3E', opacity: 0.4, symbol: 'x' }
      });
    }
    const layout = {
      title: { text: `${functionName} - Benchmark vs Model`, font: { size: 20 } },
      xaxis: { title: xLabel, gridcolor: '#E0E0E0', uirevision: functionName },
      yaxis: {
        title: 'Time (nanoseconds)',
        gridcolor: '#E0E0E0',
        autorange: true,
        rangemode: yAxisMode === 'zero' ? 'tozero' : 'normal',
        uirevision: yAxisMode
      },
      hovermode: 'closest',
      legend: {
        x: 0.02,
        y: 0.98,
        bgcolor: 'rgba(255, 255, 255, 0.8)',
        bordercolor: '#BDC3C7',
        borderwidth: 1
      },
      plot_bgcolor: '#FAFAFA',
      paper_bgcolor: '#FAFAFA'
    };
    renderMainPlot(traces, layout);
  }

  setupCostModelPage({
    slug, functionName, costModelName, arity, argumentLabels,
    render(loadedData) {
      data = loadedData;
      renderPlot();
    },
    setupControls() {
      document.getElementById('show-model').addEventListener('change', event => {
        showModel = event.target.checked;
        renderPlot();
      });
      document.getElementById('y-axis-mode').addEventListener('change', event => {
        yAxisMode = event.target.value;
        renderPlot();
      });
    }
  });
}

// Keep Plotly's sizing element inside the frame's border and padding.
function renderMainPlot(traces, layout) {
  if (!document.getElementById('main-plot')) {
    const plot = document.createElement('div');
    plot.id = 'main-plot';
    document.getElementById('plot-container').replaceChildren(plot);
  }
  plotReact('main-plot', traces, layout);
}

/**
 * Wire up a page for a builtin charged on the product of its policy list's length and the
 * depth of its `Value`'s outer map (`keepPolicies`, `dropPolicies`): the benchmark as a 3D
 * scatter, the model as points or a surface, the fit table and the coefficient editor.
 *
 * @param {Object} page
 * @param {string} page.slug           Directory name, used to highlight the nav
 * @param {string} page.functionName   Benchmark name (PascalCase, as in the CSV)
 * @param {string} page.costModelName  Cost model key (camelCase, as in the JSON)
 */
function setupPolicyFilterPage({ slug, functionName, costModelName }) {
  const arity = 2;

  let benchmarkData = [];
  let costModel = null;
  let overhead = 0;
  let axisScale = 'linear';

  /* Sizes on the horizontal axes, time on the vertical one; measured and charged at each
  point. */
  function plotTraces() {
    const traces = [{
      x: benchmarkData.map(d => d.args[0]),
      y: benchmarkData.map(d => d.args[1]),
      z: benchmarkData.map(d => d.time),
      mode: 'markers',
      type: 'scatter3d',
      name: 'Benchmark Data',
      marker: { size: 4, color: '#0033AD', opacity: 0.8 },
      hovertemplate: 'p %{x}, L %{y}<br>measured %{z:.3s} ns<extra></extra>'
    }];

    const modelTrace = modelTrace3d(costModel, benchmarkData, overhead, {
      xLog: axisScale === 'log',
      hover: 'p %{x}, L %{y}<br>charged %{z:.3s} ns<extra></extra>'
    });
    if (modelTrace) traces.push(modelTrace);
    return traces;
  }

  function renderPlot() {
    const scaled = axisScale;
    const suffix = axisScale === 'log' ? ', log' : '';
    renderMainPlot(plotTraces(), {
      // A constant `uirevision` keeps the camera the reader has rotated to across re-renders.
      uirevision: functionName,
      title: { text: `${functionName} - Benchmark vs Model (3D)`, font: { size: 20 } },
      scene: {
        xaxis: { title: `Policy list length (p${suffix})`, gridcolor: '#E0E0E0', type: scaled },
        yaxis: { title: 'Value outer map depth (L)', gridcolor: '#E0E0E0', type: 'linear' },
        zaxis: { title: `Time (ns${suffix})`, gridcolor: '#E0E0E0', type: scaled },
        camera: { eye: { x: 1.7, y: -1.7, z: 0.7 } }
      },
      showlegend: true,
      legend: {
        x: 0.02,
        y: 0.98,
        bgcolor: 'rgba(255, 255, 255, 0.8)',
        bordercolor: '#BDC3C7',
        borderwidth: 1
      },
      margin: { t: 60, b: 10, l: 10, r: 10 },
      paper_bgcolor: '#FAFAFA'
    });
  }

  function setupControls() {
    setupModelDisplay(renderPlot);
    document.querySelectorAll('input[name="axis-scale"]').forEach(r =>
      r.addEventListener('change', e => {
        axisScale = e.target.value;
        renderPlot();
      }));
  }

  setupCostModelPage({
    slug,
    functionName,
    costModelName,
    arity,
    argumentLabels: ['Policy list length (arg1)', 'Outer map depth (arg2)'],
    minimumPlotHeight: 700,
    terms: ['p', 'L'],
    render(data) {
      ({ benchmarkData, costModel, overhead } = data);
      renderPlot();
    },
    setupControls
  });
}

/**
 * Format model formula as human-readable string
 */
function formatModelFormula(modelType, coefficients, includeUnits = true) {
  const units = includeUnits ? ' picoseconds' : '';
  const formatCoeff = (val) => {
    if (val >= 1000) {
      return val.toLocaleString('en-US', { maximumFractionDigits: 0 });
    }
    return val.toLocaleString('en-US', { maximumFractionDigits: 2 });
  };

  // Support both c0/c1/c2 and intercept/slope naming
  const c0 = coefficients.c0 || coefficients.intercept || 0;
  const c1 = coefficients.c1 || coefficients.slope || 0;
  const c2 = coefficients.c2 || 0;

  switch (modelType) {
    case 'constant_cost':
      return `${formatCoeff(c0)}${units}`;

    case 'linear_in_x':
      return `${formatCoeff(c0)} + ${formatCoeff(c1)} × (arg1)${units}`;

    case 'linear_in_y':
      return `${formatCoeff(c0)} + ${formatCoeff(c1)} × (arg2)${units}`;

    case 'linear_in_z':
      return `${formatCoeff(c0)} + ${formatCoeff(c1)} × (arg3)${units}`;

    case 'quadratic_in_x':
      return `${formatCoeff(c0)} + ${formatCoeff(c1)} × (arg1) + ${formatCoeff(c2)} × (arg1)²${units}`;

    case 'quadratic_in_y':
      return `${formatCoeff(c0)} + ${formatCoeff(c1)} × (arg2) + ${formatCoeff(c2)} × (arg2)²${units}`;

    case 'quadratic_in_z':
      return `${formatCoeff(c0)} + ${formatCoeff(c1)} × (arg3) + ${formatCoeff(c2)} × (arg3)²${units}`;

    case 'linear_in_xy':
      return `${formatCoeff(c0)} + ${formatCoeff(c1)} × (arg1) + ${formatCoeff(c2)} × (arg2)${units}`;

    case 'linear_in_xz':
      return `${formatCoeff(c0)} + ${formatCoeff(c1)} × (arg1) + ${formatCoeff(c2)} × (arg3)${units}`;

    case 'linear_in_yz':
      return `${formatCoeff(c0)} + ${formatCoeff(c1)} × (arg2) + ${formatCoeff(c2)} × (arg3)${units}`;

    case 'added_sizes':
      return `${formatCoeff(c0)} + ${formatCoeff(c1)} × (sum of args)${units}`;

    case 'multiplied_sizes':
      return `${formatCoeff(c0)} + ${formatCoeff(c1)} × (product of args)${units}`;

    case 'min_size':
      return `${formatCoeff(c0)} + ${formatCoeff(c1)} × (min of args)${units}`;

    case 'max_size':
      return `${formatCoeff(c0)} + ${formatCoeff(c1)} × (max of args)${units}`;

    case 'linear_in_max_yz':
      return `${formatCoeff(c0)} + ${formatCoeff(c1)} × (arg1) + ${formatCoeff(c2)} × max(arg2, arg3)${units}`;

    case 'linear_in_x_and_y': {
      const intercept = coefficients.intercept || coefficients.c0 || 0;
      const slope1 = coefficients.slope1 || coefficients.c1 || 0;
      const slope2 = coefficients.slope2 || coefficients.c2 || 0;
      return `${formatCoeff(intercept)} + ${formatCoeff(slope1)} × (arg1) + ${formatCoeff(slope2)} × (arg2)${units}`;
    }

    case 'const_above_diagonal': {
      const constant = coefficients.constant || 0;
      const innerModel = coefficients.model;
      const innerFormula = innerModel ? formatModelFormula(innerModel.type, innerModel.arguments, includeUnits) : 'unknown';
      return `if arg1 < arg2: ${formatCoeff(constant)}${units}, else: ${innerFormula}`;
    }

    case 'const_below_diagonal': {
      const constant = coefficients.constant || 0;
      const innerModel = coefficients.model;
      const innerFormula = innerModel ? formatModelFormula(innerModel.type, innerModel.arguments, includeUnits) : 'unknown';
      return `if arg1 > arg2: ${formatCoeff(constant)}${units}, else: ${innerFormula}`;
    }

    case 'with_interaction_in_x_and_y': {
      const c00 = coefficients.c00 ?? 0;
      const c10 = coefficients.c10 ?? 0;
      const c01 = coefficients.c01 ?? 0;
      const c11 = coefficients.c11 ?? 0;
      return `${formatCoeff(c00)} + ${formatCoeff(c10)} × (arg1) + ${formatCoeff(c01)} × (arg2) + ${formatCoeff(c11)} × (arg1×arg2)${units}`;
    }

    case 'linear_in_u':
      return `${formatCoeff(c0)} + ${formatCoeff(c1)} × (arg4)${units}`;

    default:
      return `${modelType} (formula not yet implemented)`;
  }
}

/**
 * Calculate statistics from benchmark data
 */
function calculateStats(data, argIndex = null) {
  if (data.length === 0) return {};

  const times = data.map(d => d.time);
  const minTime = Math.min(...times);
  const maxTime = Math.max(...times);

  const stats = {
    dataPoints: data.length,
    minTime: minTime,
    maxTime: maxTime,
    timeRange: `${(minTime / 1000).toFixed(2)} µs - ${(maxTime / 1000).toFixed(2)} µs`
  };

  if (argIndex !== null && data[0].args.length > argIndex) {
    const argValues = data.map(d => d.args[argIndex]);
    stats.minArg = Math.min(...argValues);
    stats.maxArg = Math.max(...argValues);
  }

  return stats;
}

/**
 * Load data from URLs
 */
async function loadData(csvUrl, jsonUrl) {
  try {
    const [csvResponse, jsonResponse] = await Promise.all([
      fetch(csvUrl),
      fetch(jsonUrl)
    ]);

    // Include status and URL: a stale saved branch (deleted after its PR
    // merges) is the routine failure here, and the URL is what reveals it.
    if (!csvResponse.ok) {
      throw new Error(`CSV request returned HTTP ${csvResponse.status} for ${csvUrl}`);
    }

    if (!jsonResponse.ok) {
      throw new Error(`JSON request returned HTTP ${jsonResponse.status} for ${jsonUrl}`);
    }

    const csvText = await csvResponse.text();
    const costModelJson = await jsonResponse.json();

    const parsedData = parseCSV(csvText);

    return {
      parsedData,
      costModelJson,
      overheadMap: calculateOverhead(parsedData)
    };
  } catch (error) {
    console.error('Error loading data:', error);
    throw error;
  }
}

/**
 * Get branch name from URL query parameter
 * @returns {string|null} Branch name or null if not specified
 */
function getBranchFromUrl() {
  const params = new URLSearchParams(window.location.search);
  return params.get('branch');
}

// ============================================================================
// Shared page plumbing
// ============================================================================
// Every builtin page has the same navigation, data-source controls, URL
// scheme and loading flow; a page supplies only its identity and rendering.
// Adding a builtin page or switching to a new cost model file is done here,
// in one place.

const DEFAULT_BRANCH = 'master';
const URL_TEMPLATE = 'https://raw.githubusercontent.com/IntersectMBO/plutus/{BRANCH}/plutus-core/cost-model/data';
const GITHUB_DATA_URL = 'https://github.com/IntersectMBO/plutus/blob/master/plutus-core/cost-model/data';

const BENCH_CSV_FILE = 'benching-conway.csv';
// Variant E is the PlutusV3 cost model from the vanRossem hard fork (PV 11)
// onwards (C is the previous V3 era).
const COST_MODEL_FILE = 'builtinCostModelE.json';
const COST_MODEL_NOTE = '(PlutusV3 from PV 11 / vanRossem)';

// The home list and the chart menu share one entry per builtin page: [slug, label, description].
const PAGES = [
  ['valuedata', 'ValueData',
   'Converts a Plutus <code>Value</code> to <code>Data</code> representation. ' +
   '(2D visualization: Value Size vs Time)'],
  ['unvaluedata', 'UnValueData',
   'Converts <code>Data</code> representation back to a Plutus <code>Value</code>. ' +
   '(2D visualization: Data Size vs Time)'],
  ['valuecontains', 'ValueContains',
   'Checks if a Plutus <code>Value</code> (haystack) contains another <code>Value</code> ' +
   '(needle). (3D visualization: Container Size \u00d7 Contained Size \u00d7 Time)'],
  ['lookupcoin', 'LookupCoin',
   'Looks up a specific coin (currency symbol and token name) in a Plutus ' +
   '<code>Value</code>. (2D visualization: Value Size vs Time)'],
  ['insertcoin', 'InsertCoin',
   'Inserts a coin into a Plutus <code>Value</code> map structure. ' +
   '(2D visualization: Value Size vs Time)'],
  ['unionvalue', 'UnionValue',
   'Unions two Plutus <code>Value</code> structures into one. ' +
   '(3D visualization: Value Size \u00d7 Value Size \u00d7 Time)'],
  ['scalevalue', 'ScaleValue',
   'Multiplies a Plutus <code>Value</code> by a scalar, scaling all quantities. ' +
   '(2D visualization: Value Size vs Time)'],
  ['assetcount', 'AssetCount',
   'Returns the number of <code>(currency symbol, token name)</code> pairs in a Plutus ' +
   '<code>Value</code> in O(1) time. ' +
   '(2D visualization: Value Size vs Time - constant cost)'],
  ['policies', 'Policies',
   'Returns the currency symbols of a Plutus <code>Value</code>; linear in the number ' +
   'of policies. (2D visualization: Policy Count vs Time)'],
  ['keeppolicies', 'KeepPolicies',
   'Retains only the listed currencies of a Plutus <code>Value</code>; one outer-map ' +
   'descent per element of the list. ' +
   '(3D visualization: List Length \u00d7 Outer Map Depth \u00d7 Time)'],
  ['droppolicies', 'DropPolicies',
   'Removes the listed currencies from a Plutus <code>Value</code>; one outer-map ' +
   'descent per element of the list. ' +
   '(3D visualization: List Length \u00d7 Outer Map Depth \u00d7 Time)'],
  ['listtoarray', 'ListToArray',
   'Converts a Plutus list to an array representation. ' +
   '(2D visualization: List Size vs Time)'],
  ['lengthofarray', 'LengthOfArray',
   'Returns the length of a Plutus array in O(1) time. ' +
   '(2D visualization: Array Size vs Time - constant cost)'],
  ['indexarray', 'IndexArray',
   'Retrieves an element at a given index from a Plutus array in O(1) time. ' +
   '(2D visualization: Array Size vs Time - constant cost)'],
  ['multiindexarray', 'MultiIndexArray',
   'Looks up a list of indices in a Plutus array. The CPU model is quadratic in the ' +
   'index count. (2D visualization: Index Count vs Time, plus per-index plots)'],
  ['indexbytestring', 'IndexByteString',
   'Retrieves a byte at a given index from a ByteString in O(1) time. Performs a bounds ' +
   'check and returns the byte value (Word8). ' +
   '(2D visualization: ByteString Size vs Time - constant cost)']
].sort(([, left], [, right]) => left.localeCompare(right, 'en'));

// LocalStorage keys
const STORAGE_KEYS = {
  BRANCH: 'plutus-viz-branch',
  CSV_URL: 'plutus-viz-csv-url',
  JSON_URL: 'plutus-viz-json-url',
  DATA_SOURCE_COLLAPSED: 'plutus-viz-data-source-collapsed',
  PLOT_CONTROLS_COLLAPSED: 'plutus-viz-plot-controls-collapsed'
};

function generateUrlFromBranch(branch) {
  return URL_TEMPLATE.replace('{BRANCH}', branch);
}

function getFileUrls(baseUrl) {
  return {
    csv: `${baseUrl}/${BENCH_CSV_FILE}`,
    json: `${baseUrl}/${COST_MODEL_FILE}`
  };
}

// Load settings from localStorage (URL params take precedence)
function loadSettings() {
  const urlBranch = getBranchFromUrl();
  const params = new URLSearchParams(window.location.search);
  const urlCsv = params.get('csv');
  const urlJson = params.get('json');
  // `?csv=...&json=...` name the files outright, `?branch=...` names the branch holding
  // them; either wins over the files the browser remembers.
  const files = urlCsv && urlJson
    ? { csv: urlCsv, json: urlJson }
    : urlBranch
      ? getFileUrls(generateUrlFromBranch(urlBranch))
      : {
          csv: localStorage.getItem(STORAGE_KEYS.CSV_URL) || '',
          json: localStorage.getItem(STORAGE_KEYS.JSON_URL) || ''
        };
  return {
    branch: urlBranch || localStorage.getItem(STORAGE_KEYS.BRANCH) || DEFAULT_BRANCH,
    csvUrl: files.csv,
    jsonUrl: files.json,
    collapsed: localStorage.getItem(STORAGE_KEYS.DATA_SOURCE_COLLAPSED) === 'true'
  };
}

function saveSettings(branch, csvUrl, jsonUrl) {
  localStorage.setItem(STORAGE_KEYS.BRANCH, branch);
  localStorage.setItem(STORAGE_KEYS.CSV_URL, csvUrl);
  localStorage.setItem(STORAGE_KEYS.JSON_URL, jsonUrl);
}

// Update URL fields based on branch name
function updateUrlsFromBranch() {
  const branchInput = document.getElementById('branch-name');
  const csvInput = document.getElementById('csv-url');
  const jsonInput = document.getElementById('json-url');

  const branch = branchInput.value.trim() || DEFAULT_BRANCH;
  const urls = getFileUrls(generateUrlFromBranch(branch));

  csvInput.value = urls.csv;
  jsonInput.value = urls.json;
}

function showError(message) {
  const container = document.getElementById('plot-container');
  // The message can contain request URLs built from the user-editable
  // data-source fields, so it goes in as text, never as HTML.
  container.innerHTML = `
    <div class="error">
      <h3>Error Loading Data</h3>
      <p></p>
    </div>
  `;
  container.querySelector('.error p').textContent = message;
}

// The data-source part of the current query string, to append to a link to another page.
function dataSourceQuery() {
  const params = new URLSearchParams(window.location.search);
  const kept = new URLSearchParams();
  for (const key of ['branch', 'csv', 'json']) {
    const value = params.get(key);
    if (value) kept.set(key, value);
  }
  const query = kept.toString();
  return query ? `?${query}` : '';
}

function renderNav(active) {
  const nav = document.querySelector('nav');
  if (!nav) return;
  nav.innerHTML = `
    <a class="nav-home" href="../index.html${dataSourceQuery()}">Home</a>
    <details class="nav-picker">
      <summary aria-keyshortcuts="S">Switch builtin <kbd aria-hidden="true">S</kbd></summary>
      <div class="nav-picker-panel"></div>
    </details>
  `;
  const menu = nav.querySelector('details');
  const summary = menu.querySelector('summary');
  const panel = menu.querySelector('.nav-picker-panel');
  renderFunctionPicker(panel, '..', active);
  const search = panel.querySelector('input');

  function resetSearch() {
    search.value = '';
    search.dispatchEvent(new Event('input'));
    panel.scrollTop = 0;
  }

  menu.addEventListener('toggle', () => {
    if (!menu.open || document.activeElement === search) return;
    resetSearch();
    if (!window.matchMedia('(pointer: coarse)').matches) search.focus();
  });
  menu.addEventListener('keydown', event => {
    if (event.key !== 'Escape' || !menu.open) return;
    event.preventDefault();
    menu.open = false;
    summary.focus();
  });
  menu.addEventListener('focusout', event => {
    if (event.relatedTarget && !menu.contains(event.relatedTarget)) menu.open = false;
  });
  document.addEventListener('click', event => {
    if (menu.open && !menu.contains(event.target)) menu.open = false;
  });
  document.addEventListener('keydown', event => {
    const key = event.key?.toLowerCase();
    const opensSearch = key === 's' || (key === 'ы' && event.code === 'KeyS');
    if (!opensSearch || event.defaultPrevented || event.isComposing ||
        event.repeat || event.ctrlKey || event.metaKey || event.altKey) return;
    if (event.target.isContentEditable || event.target.closest?.('input, textarea, select')) return;
    event.preventDefault();
    if (!menu.open) {
      menu.open = true;
      resetSearch();
    }
    search.focus();
  });
}

function renderFunctionPicker(container, prefix, active = null) {
  container.innerHTML = `
    <form class="function-search" role="search">
      <label for="function-search">Find a builtin</label>
      <input id="function-search" type="search" autocomplete="off" spellcheck="false">
    </form>
    <p class="function-search-status" role="status"></p>
    <ul class="function-list" role="list"></ul>
  `;
  const form = container.querySelector('form');
  const input = form.querySelector('input');
  const status = container.querySelector('[role="status"]');
  const list = container.querySelector('ul');
  const sourceQuery = dataSourceQuery();

  function showMatches() {
    const query = input.value.trim().toLowerCase();
    const starts = [];
    const contains = [];
    for (const page of PAGES) {
      const name = page[1].toLowerCase();
      if (name.startsWith(query)) starts.push(page);
      else if (name.includes(query)) contains.push(page);
    }

    const matches = [...starts, ...contains];
    // The descriptions contain HTML from PAGES. The search text only filters the entries.
    list.innerHTML = matches.map(([slug, name, description]) => `
      <li><a href="${prefix}/${slug}/index.html${sourceQuery}"${slug === active ? ' aria-current="page"' : ''}>
        <strong>${name}</strong>
        ${active === null ? `<span class="description">${description}</span>` : ''}
      </a></li>
    `).join('');
    status.textContent = matches.length === 0 ? 'No matching builtins.'
      : query ? `${matches.length} ${matches.length === 1 ? 'match' : 'matches'}` : '';
  }

  form.addEventListener('submit', event => {
    event.preventDefault();
    if (input.value.trim()) list.querySelector('a')?.click();
  });
  input.addEventListener('input', showMatches);
  showMatches();
}

function renderFooter() {
  const footer = document.querySelector('footer');
  if (!footer) return;
  footer.innerHTML = '<p>Plutus Cost Model Visualization | ' +
    '<a href="https://github.com/IntersectMBO/plutus" target="_blank">Plutus Repository</a></p>';
}

// Fill the info-panel "Data sources" list from the shared file names.
function renderDataSources() {
  const el = document.getElementById('info-data-sources');
  if (!el) return;
  el.innerHTML = `
    <dt>Data sources:</dt>
    <dd><a href="${GITHUB_DATA_URL}/${BENCH_CSV_FILE}" target="_blank">${BENCH_CSV_FILE}</a></dd>
    <dd><a href="${GITHUB_DATA_URL}/${COST_MODEL_FILE}" target="_blank">${COST_MODEL_FILE}</a>
      ${COST_MODEL_NOTE}</dd>
  `;
}


/**
 * Wire up a builtin page.  The page supplies its identity and two callbacks;
 * everything else -- navigation, data-source controls, URL handling,
 * loading -- is shared.
 *
 * @param {Object} page
 * @param {string} page.slug            Directory name, used to highlight the nav
 * @param {string} page.functionName    Benchmark name (PascalCase, as in the CSV)
 * @param {string} page.costModelName   Cost model key (camelCase, as in the JSON)
 * @param {number} page.arity           Number of arguments, for the Nop overhead
 * @param {string[]} page.argumentLabels Labels indexed by benchmark argument
 * @param {number} [page.minimumPlotHeight] Minimum height of the plot area in pixels
 * @param {Function} page.render        Called with {benchmarkData, costModel, shippedModel,
 *                                      overhead, modelPredictions} on load and edit
 * @param {Function} page.setupControls Called once to wire plot-specific controls
 */
function setupCostModelPage(page) {
  const { argumentLabels = [] } = page;
  let loadId = 0;

  async function loadAndRenderData() {
    const id = ++loadId;
    const container = document.getElementById('plot-container');
    const plot = document.getElementById('main-plot');
    if (plot?.data) Plotly.purge(plot);
    container.innerHTML = '<div class="loading">Loading data and generating plot...</div>';
    mountInfoPanel(argumentLabels);
    renderDataSources();

    try {
      const csvUrl = document.getElementById('csv-url').value.trim();
      const jsonUrl = document.getElementById('json-url').value.trim();

      if (!csvUrl || !jsonUrl) {
        showError('Please provide both CSV and JSON file URLs');
        return;
      }

      const { parsedData, costModelJson, overheadMap } = await loadData(csvUrl, jsonUrl);
      if (id !== loadId) return;

      const benchmarkData = filterByFunction(parsedData, page.functionName);
      if (benchmarkData.length === 0) {
        showError(`No benchmark data found for ${page.functionName}`);
        return;
      }

      const shipped = extractCostModel(costModelJson, page.costModelName);
      const overhead = overheadMap[page.arity] || 0;
      updateBenchmarkInfo(benchmarkData, overhead, page.arity, argumentLabels);

      function render(costModel) {
        document.getElementById('info-model-type').textContent = costModel?.modelType ?? 'Not available';
        document.getElementById('info-model-formula').textContent = costModel
          ? formatModelFormula(costModel.modelType, costModel.coefficients)
          : 'Cost model not found';
        renderFitSummary(costModel, shipped, benchmarkData, overhead, page.terms);
        const modelPredictions = generateModelPredictions(benchmarkData, costModel, overhead);
        page.render({ benchmarkData, costModel, shippedModel: shipped, overhead, modelPredictions });
      }

      render(shipped);
      renderCoefficientEditor(shipped, render);
    } catch (error) {
      if (id !== loadId) return;
      console.error('Error loading data:', error);
      showError(`Failed to load data. Check console for details. Error: ${error.message}`);
    }
  }

  async function init() {
    renderNav(page.slug);
    renderFooter();

    const frame = document.getElementById('plot-container');
    if (page.minimumPlotHeight) {
      frame.style.setProperty('--plot-min-height', `${page.minimumPlotHeight}px`);
    }

    // The sidebar can resize the plot frame without a window resize.
    const resizeObserver = new ResizeObserver(() => {
      const plot = document.getElementById('main-plot');
      if (plot?.data && plot.offsetWidth && plot.offsetHeight) {
        Plotly.Plots.resize(plot);
      }
    });
    resizeObserver.observe(frame);

    const settings = loadSettings();

    // Collapsible sections
    const dataSourceControls = document.getElementById('data-source-controls');
    const dataSourceToggle = document.getElementById('data-source-toggle');
    if (dataSourceControls && dataSourceToggle) {
      if (settings.collapsed) {
        dataSourceControls.classList.add('collapsed');
      }
      dataSourceToggle.addEventListener('click', () => {
        const isCollapsed = dataSourceControls.classList.toggle('collapsed');
        localStorage.setItem(STORAGE_KEYS.DATA_SOURCE_COLLAPSED, isCollapsed);
      });
    }

    const plotControls = document.getElementById('plot-controls');
    const plotControlsToggle = document.getElementById('plot-controls-toggle');
    if (plotControls && plotControlsToggle) {
      if (localStorage.getItem(STORAGE_KEYS.PLOT_CONTROLS_COLLAPSED) === 'true') {
        plotControls.classList.add('collapsed');
      }
      plotControlsToggle.addEventListener('click', () => {
        const isCollapsed = plotControls.classList.toggle('collapsed');
        localStorage.setItem(STORAGE_KEYS.PLOT_CONTROLS_COLLAPSED, isCollapsed);
      });
    }

    // Data-source inputs
    const branchInput = document.getElementById('branch-name');
    const csvInput = document.getElementById('csv-url');
    const jsonInput = document.getElementById('json-url');

    branchInput.value = settings.branch;
    if (settings.csvUrl && settings.jsonUrl) {
      csvInput.value = settings.csvUrl;
      jsonInput.value = settings.jsonUrl;
    } else {
      updateUrlsFromBranch();
    }
    branchInput.addEventListener('input', updateUrlsFromBranch);

    document.getElementById('reload-data').addEventListener('click', async () => {
      const branch = branchInput.value.trim() || DEFAULT_BRANCH;
      saveSettings(branch, csvInput.value.trim(), jsonInput.value.trim());
      await loadAndRenderData();
    });

    document.getElementById('copy-link').addEventListener('click', () => {
      const branch = branchInput.value.trim() || DEFAULT_BRANCH;
      const url = new URL(window.location.href);
      url.search = '';
      url.searchParams.set('branch', branch);
      navigator.clipboard.writeText(url.toString());
      const btn = document.getElementById('copy-link');
      const original = btn.textContent;
      btn.textContent = 'Copied!';
      setTimeout(() => btn.textContent = original, 1500);
    });

    page.setupControls();

    await loadAndRenderData();
  }

  document.addEventListener('DOMContentLoaded', init);
}
