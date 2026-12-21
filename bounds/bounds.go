package bounds

func InBounds(offset, count, size uint64) bool {
	return offset <= size && count <= size-offset
}
