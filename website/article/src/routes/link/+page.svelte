<script>
	import { FigureGraph, Grid } from '@fluid-org/fluid';

</script>

<Grid>
	<div></div>
	<div></div>
	<div class="flex-left-align">
		<h3>Link tooltip</h3>
		<p>Hovering a link shows the value that it selects; a long value is cut at 200 characters.</p>
	</div>

	<div></div>

	<div class="flex-left-align">
		<FigureGraph graph="../graph/link.json" />
	</div>
</Grid>
