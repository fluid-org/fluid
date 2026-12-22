<script>
	import { DataPane, FigureGraph, Grid } from '@fluid-org/fluid';

	let showDataPane = false;

	const toggleDataPane = () => {
		showDataPane = !showDataPane;
	};
</script>

<Grid {showDataPane}>
	<div></div>
	<div></div>
	<div class="flex-left-align">
		<h3>Link tooltip</h3>
		<p>Hovering a link shows the value that it selects; a long value is cut at 200 characters.</p>
	</div>

	<DataPane {showDataPane} toggle={toggleDataPane}>
		<div id="fig-data-pane" class="flex-right-align data-pane">
			<div id="fig-input" class="data-pane-column"></div>
		</div>
	</DataPane>

	<div class="flex-left-align">
		<FigureGraph graph="../graph/link.json" />
	</div>
</Grid>
