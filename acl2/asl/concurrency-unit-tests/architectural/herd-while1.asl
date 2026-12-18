func main() => integer
begin
    let addr = '0000000000000000000000000000000000000000000000000000000000001000';
    var x: integer = UInt(read_memory{8}(addr));
    var y: integer = 0;
    while x > 0 do
        y = y + 2;
        x = x - 1;
    end;
    write_memory{8}(addr, y[0+:8]);
    return 0;
end;
