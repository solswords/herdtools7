func main() => integer
begin
    let addr = '1111111111111111111111111111111111111111111111111111111111111111';
    if FALSE then
        let skipped = read_memory{8}(addr);
    end;
    let taken = read_memory{8}(addr);
    return 0;
end;
