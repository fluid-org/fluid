<script>
	import { FigureGraph, Grid } from '@fluid-org/fluid';

</script>

<Grid>
	<div></div>
	<div></div>
	<div class="flex-left-align">
		<h3>Plot colours</h3>
		<p>
			Illustrative decimal-year series with plot colours set to Pastel1, and to PlotColours with a
			colour for each plot name.
		</p>
	</div>

	<div></div>

	<div class="flex-left-align">
		<FigureGraph graph="../graph/colours.json" />
	</div>
</Grid>
