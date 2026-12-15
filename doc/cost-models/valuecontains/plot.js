// ValueContains plot configuration and rendering (3D)

// Configuration
const FUNCTION_NAME = 'ValueContains';  // CSV uses PascalCase
const COST_MODEL_NAME = 'valueContains';  // JSON uses camelCase
const ARITY = 2;

// Global state
let benchmarkData = [];
let costModel = null; // the shipped model, or the coefficients typed into the info panel
let overhead = 0;
let zAxisMode = 'zero';

setupCostModelPage({
  slug: 'valuecontains',
  functionName: FUNCTION_NAME,
  costModelName: COST_MODEL_NAME,
  arity: ARITY,
  argumentLabels: ['Container size (arg1)', 'Contained size (arg2)'],
  render(data) {
    ({ benchmarkData, costModel, overhead } = data);
    renderPlot();
  },
  setupControls
});

function renderPlot() {
  // Prepare benchmark trace (3D scatter)
  const benchmarkX = benchmarkData.map(d => d.args[0]);
  const benchmarkY = benchmarkData.map(d => d.args[1]);
  const benchmarkZ = benchmarkData.map(d => d.time);

  const benchmarkTrace = {
    x: benchmarkX,
    y: benchmarkY,
    z: benchmarkZ,
    mode: 'markers',
    type: 'scatter3d',
    name: 'Benchmark Data',
    marker: {
      size: 4,
      color: '#0033AD',
      opacity: 0.7
    }
  };

  const traces = [benchmarkTrace];

  const modelTrace = modelTrace3d(costModel, benchmarkData, overhead);
  if (modelTrace) traces.push(modelTrace);

  // Layout configuration
  const layout = {
    // A constant `uirevision` keeps the camera the reader has rotated to across re-renders.
    uirevision: FUNCTION_NAME,
    title: {
      text: `${FUNCTION_NAME} - Benchmark vs Model (3D)`,
      font: { size: 20 }
    },
    scene: {
      xaxis: {
        title: 'Container Size (haystack)',
        gridcolor: '#E0E0E0'
      },
      yaxis: {
        title: 'Contained Size (needle)',
        gridcolor: '#E0E0E0'
      },
      zaxis: {
        title: 'Time (nanoseconds)',
        gridcolor: '#E0E0E0'
      }
    },
    showlegend: true,
    legend: {
      x: 0.02,
      y: 0.98,
      bgcolor: 'rgba(255, 255, 255, 0.8)',
      bordercolor: '#BDC3C7',
      borderwidth: 1
    },
    paper_bgcolor: '#FAFAFA'
  };

  const allZ = traces.flatMap(trace => trace.z.flat());
  setTimeAxisRange(layout.scene.zaxis, allZ, zAxisMode);

  // Config
  const config = {
    responsive: true,
    displayModeBar: true,
    displaylogo: false
  };

  plotReact('plot-container', traces, layout, config);
}

function setupControls() {
  setupModelDisplay(renderPlot);

  // Z-axis mode selector
  const zAxisModeSelect = document.getElementById('z-axis-mode');
  zAxisModeSelect.addEventListener('change', (e) => {
    zAxisMode = e.target.value;
    renderPlot();
  });
}
